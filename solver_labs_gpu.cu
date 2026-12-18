// High-throughput GPU Memetic Tabu + D4-Aligned Crossover + 2-Flip Polish
// Solver for the Bernasconi Model / Low Autocorrelation Binary Sequences (LABS).
// Designed for NVIDIA Grace Blackwell GB10 (sm_121a) with bank-conflict-free shared memory.

#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

#include <algorithm>
#include <chrono>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <vector>

#define CUDA_CHECK(call)                                                       \
    do {                                                                       \
        cudaError_t err__ = (call);                                            \
        if (err__ != cudaSuccess) {                                            \
            fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,   \
                    cudaGetErrorString(err__));                                \
            exit(1);                                                           \
        }                                                                      \
    } while (0)

struct SeqPack {
    uint64_t w[4];  // Supports N up to 256
};

// -------------------- Device PRNG (xorshift64*) --------------------
__device__ __forceinline__ uint64_t xorshift64(uint64_t& state) {
    uint64_t x = state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

__device__ __forceinline__ int rand_int(uint64_t& state, int lo, int hi) {
    // inclusive [lo, hi]
    uint64_t r = xorshift64(state);
    uint32_t span = (uint32_t)(hi - lo + 1);
    return lo + (int)((r >> 32) % span);
}

__device__ __forceinline__ float rand_float(uint64_t& state) {
    uint64_t r = xorshift64(state);
    return (float)((r >> 40) * (1.0 / 16777216.0));
}

// -------------------- Device bit-pack helpers --------------------
__device__ __forceinline__ int get_bit(const SeqPack& p, int i) {
    return (int)((p.w[i >> 6] >> (i & 63)) & 1ULL);
}

__device__ __forceinline__ void set_bit(SeqPack& p, int i, int b) {
    uint64_t mask = 1ULL << (i & 63);
    if (b)
        p.w[i >> 6] |= mask;
    else
        p.w[i >> 6] &= ~mask;
}

__device__ __forceinline__ void flip_bit(SeqPack& p, int i) {
    p.w[i >> 6] ^= (1ULL << (i & 63));
}

__device__ __forceinline__ void mask_unused(SeqPack& p, int N) {
    for (int m = 0; m < 4; ++m) {
        int start = m * 64;
        if (start >= N) {
            p.w[m] = 0ULL;
        } else if (start + 64 > N) {
            int rem = N - start;
            p.w[m] &= ((1ULL << rem) - 1ULL);
        }
    }
}

__device__ __forceinline__ SeqPack reverse_seq(const SeqPack& in, int N) {
    SeqPack out = {{0ULL, 0ULL, 0ULL, 0ULL}};
    for (int i = 0; i < N; ++i) {
        int b = get_bit(in, N - 1 - i);
        if (b) out.w[i >> 6] |= (1ULL << (i & 63));
    }
    return out;
}

__device__ __forceinline__ SeqPack apply_d4(const SeqPack& in, int g, int N) {
    // g in [0..7]: bit0=neg, bit1=alt, bit2=rev
    SeqPack s = (g & 4) ? reverse_seq(in, N) : in;
    uint64_t xor_mask = 0ULL;
    if (g & 1) xor_mask ^= ~0ULL;
    if (g & 2) xor_mask ^= 0xAAAAAAAAAAAAAAAAULL;
    for (int m = 0; m < 4; ++m) s.w[m] ^= xor_mask;
    mask_unused(s, N);
    return s;
}

__device__ __forceinline__ int hamming_dist(const SeqPack& a, const SeqPack& b, int N) {
    int d = 0;
    int words = (N + 63) >> 6;
    for (int m = 0; m < words; ++m) {
        d += __popcll(a.w[m] ^ b.w[m]);
    }
    return d;
}

__device__ __forceinline__ SeqPack d4_aligned_crossover(
    const SeqPack& p1, const SeqPack& p2, int N, float p_mut, uint64_t& rng) {
    // Find g* in D4 minimizing Hamming distance between p1 and g(p2)
    int best_g = 0;
    int best_d = N + 1;
    for (int g = 0; g < 8; ++g) {
        SeqPack cand = apply_d4(p2, g, N);
        int d = hamming_dist(p1, cand, N);
        if (d < best_d) {
            best_d = d;
            best_g = g;
        }
    }
    SeqPack q2 = apply_d4(p2, best_g, N);
    SeqPack child = {{0ULL, 0ULL, 0ULL, 0ULL}};

    uint64_t mode = (xorshift64(rng) >> 32) % 3ULL;
    if (mode == 0ULL) {
        // Uniform crossover
        int words = (N + 63) >> 6;
        for (int m = 0; m < words; ++m) {
            uint64_t umask = xorshift64(rng);
            child.w[m] = (p1.w[m] & umask) | (q2.w[m] & ~umask);
        }
    } else if (mode == 1ULL) {
        // 1-point crossover
        int cut = rand_int(rng, 1, N - 1);
        for (int i = 0; i < N; ++i) {
            int b = (i < cut) ? get_bit(p1, i) : get_bit(q2, i);
            if (b) child.w[i >> 6] |= (1ULL << (i & 63));
        }
    } else {
        // 2-point crossover
        int c1 = rand_int(rng, 0, N - 1);
        int c2 = rand_int(rng, 0, N - 1);
        if (c1 > c2) { int tmp = c1; c1 = c2; c2 = tmp; }
        for (int i = 0; i < N; ++i) {
            int b = (i >= c1 && i <= c2) ? get_bit(q2, i) : get_bit(p1, i);
            if (b) child.w[i >> 6] |= (1ULL << (i & 63));
        }
    }

    // Mutate
    for (int i = 0; i < N; ++i) {
        if (rand_float(rng) < p_mut) {
            flip_bit(child, i);
        }
    }
    mask_unused(child, N);
    return child;
}

// -------------------- Block-wide parallel reduction --------------------
template <int BLOCK_THREADS>
__device__ __forceinline__ uint64_t block_reduce_min_u64(
    uint64_t val, volatile uint64_t* warp_scratch) {
    const int tid = threadIdx.x;
    const int lane = tid & 31;
    const int wid = tid >> 5;
    const int num_warps = BLOCK_THREADS >> 5;

    for (int offset = 16; offset > 0; offset >>= 1) {
        uint64_t other = __shfl_down_sync(0xFFFFFFFFU, val, offset);
        if (other < val) val = other;
    }
    if (lane == 0) warp_scratch[wid] = val;
    __syncthreads();

    if (wid == 0) {
        uint64_t v = (lane < num_warps) ? warp_scratch[lane] : ~0ULL;
        for (int offset = 16; offset > 0; offset >>= 1) {
            uint64_t other = __shfl_down_sync(0xFFFFFFFFU, v, offset);
            if (other < v) v = other;
        }
        if (lane == 0) warp_scratch[0] = v;
    }
    __syncthreads();
    return warp_scratch[0];
}

template <int BLOCK_THREADS>
__device__ __forceinline__ int block_reduce_sum_i32(
    int val, volatile int32_t* warp_scratch) {
    const int tid = threadIdx.x;
    const int lane = tid & 31;
    const int wid = tid >> 5;
    const int num_warps = BLOCK_THREADS >> 5;

    for (int offset = 16; offset > 0; offset >>= 1) {
        val += __shfl_down_sync(0xFFFFFFFFU, val, offset);
    }
    if (lane == 0) warp_scratch[wid] = val;
    __syncthreads();

    if (wid == 0) {
        int v = (lane < num_warps) ? warp_scratch[lane] : 0;
        for (int offset = 16; offset > 0; offset >>= 1) {
            v += __shfl_down_sync(0xFFFFFFFFU, v, offset);
        }
        if (lane == 0) warp_scratch[0] = v;
    }
    __syncthreads();
    return warp_scratch[0];
}

// Compute s_pad and C[1..N-1] and return exact E
template <int MAX_N>
__device__ void init_state_from_pack(
    const SeqPack& seq,
    int N,
    int8_t* s_pad,
    int16_t* C,
    volatile int32_t* red_i32,
    int& out_E) {
    const int tid = threadIdx.x;
    // Clear s_pad (3 * MAX_N entries)
    for (int i = tid; i < 3 * MAX_N; i += MAX_N) {
        s_pad[i] = 0;
    }
    __syncthreads();

    if (tid < N) {
        s_pad[MAX_N + tid] = get_bit(seq, tid) ? (int8_t)1 : (int8_t)-1;
    }
    __syncthreads();

    int my_c2 = 0;
    if (tid >= 1 && tid < N) {
        int k = tid;
        int sum = 0;
        for (int i = 0; i < N - k; ++i) {
            sum += (int)s_pad[MAX_N + i] * (int)s_pad[MAX_N + i + k];
        }
        C[k] = (int16_t)sum;
        my_c2 = sum * sum;
    }
    int total_E = block_reduce_sum_i32<MAX_N>(my_c2, red_i32);
    if (tid == 0) out_E = total_E;
    __syncthreads();
}

template <int MAX_N>
__device__ void apply_single_flip_parallel(
    int p_star,
    int dE,
    int N,
    int8_t* s_pad,
    int16_t* C,
    int& cur_E) {
    const int tid = threadIdx.x;
    int sp_old = (int)s_pad[MAX_N + p_star];
    if (tid >= 1 && tid < N) {
        int k = tid;
        int v = (int)s_pad[MAX_N + p_star - k] + (int)s_pad[MAX_N + p_star + k];
        C[k] -= (int16_t)(2 * sp_old * v);
    }
    __syncthreads();
    if (tid == 0) {
        s_pad[MAX_N + p_star] = (int8_t)(-sp_old);
        cur_E += dE;
    }
    __syncthreads();
}

template <int MAX_N>
__device__ void store_spad_to_pack(int N, const int8_t* s_pad, SeqPack& out) {
    out.w[0] = out.w[1] = out.w[2] = out.w[3] = 0ULL;
    for (int i = 0; i < N; ++i) {
        if (s_pad[MAX_N + i] > 0) {
            out.w[i >> 6] |= (1ULL << (i & 63));
        }
    }
}

// -------------------- Tabu Search + Deep Basin Polish + 2-Flip --------------------
template <int MAX_N>
__device__ void run_tabu_burst(
    int N,
    int maxIter,
    int minTabu,
    int maxTabu,
    int8_t* s_pad,
    int16_t* C,
    int32_t* tabu,
    volatile uint64_t* red_u64,
    int& cur_E,
    int& best_E_ts,
    SeqPack& best_seq_ts,
    uint64_t& rng,
    uint64_t& step_counter) {
    const int tid = threadIdx.x;
    if (tid < N) tabu[tid] = 0;
    __syncthreads();

    for (int t = 1; t <= maxIter; ++t) {
        uint64_t key = ~0ULL;
        if (tid < N) {
            int sp = (int)s_pad[MAX_N + tid];
            int sum = 0;
            #pragma unroll 4
            for (int k = 1; k < N; ++k) {
                int v = (int)s_pad[MAX_N + tid - k] + (int)s_pad[MAX_N + tid + k];
                sum += v * (v - sp * (int)C[k]);
            }
            int dE = 4 * sum;
            bool forbidden = (tabu[tid] >= t) && (cur_E + dE >= best_E_ts);
            // Per-thread deterministic-yet-varied 24-bit tie-breaker mixed with block rng
            uint64_t h = rng ^ ((uint64_t)tid * 0x9E3779B97F4A7C15ULL) ^ ((uint64_t)t * 0xBF58476D1CE4E5B9ULL);
            h ^= h >> 30;
            h *= 0xBF58476D1CE4E5B9ULL;
            h ^= h >> 27;
            uint32_t tie = (uint32_t)(h & 0xFFFFFFU);

            key = ((uint64_t)(forbidden ? 1ULL : 0ULL) << 62) |
                  ((uint64_t)(uint32_t)(dE + 100000000) << 32) |
                  ((uint64_t)tie << 8) |
                  (uint64_t)tid;
        }
        uint64_t best_key = block_reduce_min_u64<MAX_N>(key, red_u64);
        int p_star = (int)(best_key & 0xFFULL);
        int best_dE = (int)((uint32_t)((best_key >> 32) & 0x3FFFFFFFULL)) - 100000000;

        apply_single_flip_parallel<MAX_N>(p_star, best_dE, N, s_pad, C, cur_E);

        if (tid == 0) {
            int tenure = rand_int(rng, minTabu, maxTabu);
            tabu[p_star] = t + tenure;
            step_counter += (uint64_t)N;
            if (cur_E < best_E_ts) {
                best_E_ts = cur_E;
                store_spad_to_pack<MAX_N>(N, s_pad, best_seq_ts);
            }
        }
        __syncthreads();
    }
}

template <int MAX_N>
__device__ void run_2flip_polish(
    int N,
    int8_t* s_pad,
    int16_t* C,
    volatile uint64_t* red_u64,
    volatile int32_t* red_i32,
    int& cur_E,
    int& best_E,
    SeqPack& best_seq,
    uint64_t& step_counter) {
    const int tid = threadIdx.x;
    const int num_pairs = (N * (N - 1)) / 2;

    for (int round = 0; round < 16; ++round) {
        uint64_t local_best = ~0ULL;
        for (int idx = tid; idx < num_pairs; idx += MAX_N) {
            // Exact mapping idx -> (i, j) with 0 <= i < j < N
            int rem = idx;
            int i = 0;
            while (rem >= (N - 1 - i)) {
                rem -= (N - 1 - i);
                ++i;
            }
            int j = i + 1 + rem;

            int si = (int)s_pad[MAX_N + i];
            int sj = (int)s_pad[MAX_N + j];
            int diff_ij = j - i;
            int dE = 0;
            for (int k = 1; k < N; ++k) {
                int vi = (int)s_pad[MAX_N + i - k] + (int)s_pad[MAX_N + i + k];
                int vj = (int)s_pad[MAX_N + j - k] + (int)s_pad[MAX_N + j + k];
                int dc = -2 * (si * vi + sj * vj);
                if (k == diff_ij) dc += 4 * si * sj;
                dE += dc * (2 * (int)C[k] + dc);
            }
            if (dE < 0) {
                uint64_t key = ((uint64_t)(uint32_t)(dE + 100000000) << 16) |
                               ((uint64_t)i << 8) | (uint64_t)j;
                if (key < local_best) local_best = key;
            }
        }
        if (tid == 0) step_counter += (uint64_t)num_pairs;
        uint64_t gbest = block_reduce_min_u64<MAX_N>(local_best, red_u64);
        if (gbest == ~0ULL) break;

        int best_dE = (int)((uint32_t)(gbest >> 16)) - 100000000;
        int i_star = (int)((gbest >> 8) & 0xFFULL);
        int j_star = (int)(gbest & 0xFFULL);
        if (best_dE >= 0) break;

        // Flip i_star then j_star using exact single-flip update
        apply_single_flip_parallel<MAX_N>(i_star, 0, N, s_pad, C, cur_E);
        apply_single_flip_parallel<MAX_N>(j_star, 0, N, s_pad, C, cur_E);

        // Recompute cur_E cleanly from C in parallel
        int my_c2 = (tid >= 1 && tid < N) ? ((int)C[tid] * (int)C[tid]) : 0;
        int exact_E = block_reduce_sum_i32<MAX_N>(my_c2, red_i32);
        if (tid == 0) {
            cur_E = exact_E;
            if (cur_E < best_E) {
                best_E = cur_E;
                store_spad_to_pack<MAX_N>(N, s_pad, best_seq);
            }
        }
        __syncthreads();
    }
}

// -------------------- Main Memetic Tabu Epoch Kernel --------------------
template <int MAX_N>
__global__ void memetic_tabu_epoch_kernel(
    int N,
    int K,
    int epoch_gens,
    int target_E,
    int stop_on_target,
    int polish_gap,
    int do_init,
    SeqPack* d_pop,
    int32_t* d_popE,
    SeqPack* d_island_best_seq,
    int32_t* d_island_best_E,
    int32_t* d_island_best_idx,
    uint8_t* d_island_reseed_flag,
    uint64_t* d_rng,
    uint64_t* d_evals,
    int* d_stop_flag) {
    const int bid = blockIdx.x;
    const int tid = threadIdx.x;

    __shared__ int8_t s_pad[3 * MAX_N];
    __shared__ int16_t C[MAX_N];
    __shared__ int32_t tabu[MAX_N];
    __shared__ uint64_t red_u64[16];
    __shared__ int32_t red_i32[16];

    __shared__ SeqPack s_child;
    __shared__ SeqPack s_best_ts;
    __shared__ int s_cur_E;
    __shared__ int s_best_E_ts;
    __shared__ int s_island_best_E;
    __shared__ int s_island_best_idx;
    __shared__ int s_maxIter;
    __shared__ int s_minTabu;
    __shared__ int s_maxTabu;
    __shared__ int s_do_polish;
    __shared__ int s_quit;
    __shared__ uint64_t s_rng;
    __shared__ uint64_t s_steps;

    SeqPack* pop = d_pop + (size_t)bid * K;
    int32_t* popE = d_popE + (size_t)bid * K;

    if (tid == 0) {
        s_rng = d_rng[bid];
        s_steps = 0;
        s_quit = 0;
        s_island_best_E = d_island_best_E[bid];
        s_island_best_idx = d_island_best_idx[bid];
    }
    __syncthreads();

    // Optional initialization or stagnation reseed
    if (do_init || d_island_reseed_flag[bid] != 0) {
        int mode = (tid == 0) ? d_island_reseed_flag[bid] : 0;
        if (tid == 0) {
            s_island_best_E = 1000000000;
            s_island_best_idx = 0;
        }
        __syncthreads();

        for (int idx = 0; idx < K; ++idx) {
            if (tid == 0) {
                SeqPack seq = {{0ULL, 0ULL, 0ULL, 0ULL}};
                if (mode == 2 && idx == 0) {
                    // Keep injected elite at slot 0 if mode == 2 (strong perturb population around slot 0)
                    seq = pop[0];
                } else if (mode == 2 && idx < K / 2) {
                    seq = pop[0];
                    int nflips = rand_int(s_rng, max(4, N / 8), max(8, N / 3));
                    for (int f = 0; f < nflips; ++f) {
                        flip_bit(seq, rand_int(s_rng, 0, N - 1));
                    }
                    mask_unused(seq, N);
                } else {
                    for (int m = 0; m < 4; ++m) seq.w[m] = xorshift64(s_rng);
                    mask_unused(seq, N);
                }
                s_child = seq;
            }
            __syncthreads();
            int E_val = 0;
            init_state_from_pack<MAX_N>(s_child, N, s_pad, C, red_i32, E_val);
            if (tid == 0) {
                pop[idx] = s_child;
                popE[idx] = E_val;
                if (E_val < s_island_best_E) {
                    s_island_best_E = E_val;
                    s_island_best_idx = idx;
                    d_island_best_seq[bid] = s_child;
                    d_island_best_E[bid] = E_val;
                }
            }
            __syncthreads();
        }
        if (tid == 0) {
            d_island_best_idx[bid] = s_island_best_idx;
            d_island_reseed_flag[bid] = 0;
        }
        __syncthreads();
    }

    // Diversification across islands: 75% standard p_mut = 1/N, 25% higher p_mut = 1.6/N
    const float p_mut = ((bid & 3) == 3) ? (1.6f / (float)N) : (1.0f / (float)N);
    const float p_comb = 0.90f;

    for (int gen = 0; gen < epoch_gens; ++gen) {
        if (tid == 0) {
            if (stop_on_target && (*d_stop_flag != 0)) {
                s_quit = 1;
            } else {
                // Select parents via binary tournament
                SeqPack child;
                if (rand_float(s_rng) < p_comb) {
                    int a1 = rand_int(s_rng, 0, K - 1);
                    int a2 = rand_int(s_rng, 0, K - 1);
                    int p1_idx = (popE[a1] <= popE[a2]) ? a1 : a2;

                    int b1 = rand_int(s_rng, 0, K - 1);
                    int b2 = rand_int(s_rng, 0, K - 1);
                    int p2_idx = (popE[b1] <= popE[b2]) ? b1 : b2;
                    if (p1_idx == p2_idx) p2_idx = (p1_idx + 1) % K;

                    child = d4_aligned_crossover(pop[p1_idx], pop[p2_idx], N, p_mut, s_rng);
                } else {
                    int p_idx = rand_int(s_rng, 0, K - 1);
                    child = pop[p_idx];
                    for (int i = 0; i < N; ++i) {
                        if (rand_float(s_rng) < p_mut) flip_bit(child, i);
                    }
                    mask_unused(child, N);
                }
                s_child = child;
                int it = rand_int(s_rng, N / 2, (3 * N) / 2);
                if (it < 8) it = 8;
                s_maxIter = it;
                s_minTabu = max(2, (int)(0.10f * it));
                s_maxTabu = max(s_minTabu + 1, (int)(0.16f * it));
            }
        }
        __syncthreads();
        if (s_quit) break;

        init_state_from_pack<MAX_N>(s_child, N, s_pad, C, red_i32, s_cur_E);
        if (tid == 0) {
            s_best_E_ts = s_cur_E;
            s_best_ts = s_child;
        }
        __syncthreads();

        run_tabu_burst<MAX_N>(
            N, s_maxIter, s_minTabu, s_maxTabu,
            s_pad, C, tabu, red_u64,
            s_cur_E, s_best_E_ts, s_best_ts, s_rng, s_steps);

        if (tid == 0) {
            s_do_polish = (s_best_E_ts <= s_island_best_E + polish_gap) ? 1 : 0;
        }
        __syncthreads();

        if (s_do_polish) {
            // Deep Tabu burst from best_ts
            init_state_from_pack<MAX_N>(s_best_ts, N, s_pad, C, red_i32, s_cur_E);
            int burst_iter = 4 * N;
            int b_min = max(2, N / 12);
            int b_max = max(b_min + 2, N / 6);
            run_tabu_burst<MAX_N>(
                N, burst_iter, b_min, b_max,
                s_pad, C, tabu, red_u64,
                s_cur_E, s_best_E_ts, s_best_ts, s_rng, s_steps);

            // Followed by exact 2-flip descent on s_best_ts
            init_state_from_pack<MAX_N>(s_best_ts, N, s_pad, C, red_i32, s_cur_E);
            run_2flip_polish<MAX_N>(
                N, s_pad, C, red_u64, red_i32,
                s_cur_E, s_best_E_ts, s_best_ts, s_steps);
        }

        if (tid == 0) {
            // Diversity-preserving elitist replacement
            bool dup = false;
            int words = (N + 63) >> 6;
            for (int idx = 0; idx < K; ++idx) {
                if (popE[idx] == s_best_E_ts) {
                    bool same = true;
                    for (int m = 0; m < words; ++m) {
                        if (pop[idx].w[m] != s_best_ts.w[m]) { same = false; break; }
                    }
                    if (same) { dup = true; break; }
                }
            }

            if (!dup) {
                // Pick worst of 3 random non-elite slots
                int rep = -1;
                int rep_E = -1;
                for (int tries = 0; tries < 3; ++tries) {
                    int r = rand_int(s_rng, 0, K - 1);
                    if (r == s_island_best_idx) r = (r + 1) % K;
                    if (rep == -1 || popE[r] > rep_E) {
                        rep = r;
                        rep_E = popE[r];
                    }
                }
                pop[rep] = s_best_ts;
                popE[rep] = s_best_E_ts;

                if (s_best_E_ts < s_island_best_E) {
                    s_island_best_E = s_best_E_ts;
                    s_island_best_idx = rep;
                    d_island_best_seq[bid] = s_best_ts;
                    d_island_best_E[bid] = s_best_E_ts;
                    d_island_best_idx[bid] = rep;
                    if (s_best_E_ts <= target_E && stop_on_target) {
                        atomicExch(d_stop_flag, 1);
                        s_quit = 1;
                    }
                }
            }
        }
        __syncthreads();
        if (s_quit) break;
    }

    if (tid == 0) {
        d_rng[bid] = s_rng;
        d_evals[bid] += s_steps;
    }
}

// -------------------- Selftest Kernel (1 block) --------------------
template <int MAX_N>
__global__ void selftest_kernel(
    int N,
    SeqPack seq,
    int num_flips,
    int* d_errors,
    int* d_twoflip_errors) {
    __shared__ int8_t s_pad[3 * MAX_N];
    __shared__ int16_t C[MAX_N];
    __shared__ uint64_t red_u64[16];
    __shared__ int32_t red_i32[16];
    __shared__ int cur_E;
    __shared__ uint64_t rng;

    const int tid = threadIdx.x;
    if (tid == 0) rng = 0x123456789ABCDEFULL;
    __syncthreads();

    init_state_from_pack<MAX_N>(seq, N, s_pad, C, red_i32, cur_E);

    auto brute_eval_C_and_E = [&](int& bE) {
        int sumE = 0;
        for (int k = 1; k < N; ++k) {
            int ck = 0;
            for (int i = 0; i < N - k; ++i) {
                ck += (int)s_pad[MAX_N + i] * (int)s_pad[MAX_N + i + k];
            }
            if (ck != (int)C[k]) atomicAdd(d_errors, 1);
            sumE += ck * ck;
        }
        bE = sumE;
    };

    for (int step = 0; step < num_flips; ++step) {
        // Compute dE for all p in parallel
        int gpu_dE = 0;
        if (tid < N) {
            int sp = (int)s_pad[MAX_N + tid];
            int sum = 0;
            for (int k = 1; k < N; ++k) {
                int v = (int)s_pad[MAX_N + tid - k] + (int)s_pad[MAX_N + tid + k];
                sum += v * (v - sp * (int)C[k]);
            }
            gpu_dE = 4 * sum;
        }
        __shared__ int s_dE[MAX_N];
        if (tid < N) s_dE[tid] = gpu_dE;
        __syncthreads();

        __shared__ int p_star;
        if (tid == 0) {
            p_star = rand_int(rng, 0, N - 1);
        }
        __syncthreads();

        apply_single_flip_parallel<MAX_N>(p_star, s_dE[p_star], N, s_pad, C, cur_E);

        if (tid == 0) {
            int exact_E = 0;
            brute_eval_C_and_E(exact_E);
            if (exact_E != cur_E) atomicAdd(d_errors, 1);

            // Every 100 steps, also check 50 random 2-flip formulas against brute-force
            if (step % 100 == 0) {
                for (int q = 0; q < 50; ++q) {
                    int i = rand_int(rng, 0, N - 2);
                    int j = rand_int(rng, i + 1, N - 1);
                    int si = (int)s_pad[MAX_N + i];
                    int sj = (int)s_pad[MAX_N + j];
                    int diff_ij = j - i;
                    int fast_dE = 0;
                    for (int k = 1; k < N; ++k) {
                        int vi = (int)s_pad[MAX_N + i - k] + (int)s_pad[MAX_N + i + k];
                        int vj = (int)s_pad[MAX_N + j - k] + (int)s_pad[MAX_N + j + k];
                        int dc = -2 * (si * vi + sj * vj);
                        if (k == diff_ij) dc += 4 * si * sj;
                        fast_dE += dc * (2 * (int)C[k] + dc);
                    }
                    // Brute force flip i and j
                    s_pad[MAX_N + i] = -si;
                    s_pad[MAX_N + j] = -sj;
                    int after_E = 0;
                    for (int k = 1; k < N; ++k) {
                        int ck = 0;
                        for (int x = 0; x < N - k; ++x) ck += (int)s_pad[MAX_N + x] * (int)s_pad[MAX_N + x + k];
                        after_E += ck * ck;
                    }
                    s_pad[MAX_N + i] = si;
                    s_pad[MAX_N + j] = sj;
                    if (after_E - exact_E != fast_dE) atomicAdd(d_twoflip_errors, 1);
                }
            }
        }
        __syncthreads();
    }
    (void)red_u64;
}

// -------------------- Host exact verification & hex helpers --------------------
static int eval_labs_host(const SeqPack& seq, int N) {
    std::vector<int> s(N);
    for (int i = 0; i < N; ++i) {
        int b = (int)((seq.w[i >> 6] >> (i & 63)) & 1ULL);
        s[i] = b ? 1 : -1;
    }
    int E = 0;
    for (int k = 1; k < N; ++k) {
        int ck = 0;
        for (int i = 0; i < N - k; ++i) ck += s[i] * s[i + k];
        E += ck * ck;
    }
    return E;
}

static std::string seq_to_bitstring(const SeqPack& seq, int N) {
    std::string out(N, '0');
    for (int i = 0; i < N; ++i) {
        int b = (int)((seq.w[i >> 6] >> (i & 63)) & 1ULL);
        out[i] = b ? '1' : '0';
    }
    return out;
}

static std::string seq_to_hex_msb(const SeqPack& seq, int N) {
    int hex_len = (N + 3) / 4;
    int total_bits = hex_len * 4;
    std::string hx(hex_len, '0');
    for (int h = 0; h < hex_len; ++h) {
        int val = 0;
        for (int b = 0; b < 4; ++b) {
            int idx = h * 4 + b;
            int bit = 0;
            if (idx < N) bit = (int)((seq.w[idx >> 6] >> (idx & 63)) & 1ULL);
            val = (val << 1) | bit;
        }
        (void)total_bits;
        hx[h] = "0123456789ABCDEF"[val];
    }
    return hx;
}

static void save_json(const std::string& path, int N, int E, const SeqPack& seq,
                      double elapsed_s, uint64_t total_evals, uint64_t seed) {
    double mf = (double)(N * N) / (2.0 * (double)E);
    std::ofstream f(path);
    if (!f) {
        fprintf(stderr, "Warning: could not write %s\n", path.c_str());
        return;
    }
    f << "{\n"
      << "  \"N\": " << N << ",\n"
      << "  \"E\": " << E << ",\n"
      << "  \"MF\": " << std::fixed << std::setprecision(6) << mf << ",\n"
      << "  \"hex\": \"" << seq_to_hex_msb(seq, N) << "\",\n"
      << "  \"bitstring\": \"" << seq_to_bitstring(seq, N) << "\",\n"
      << "  \"elapsed_s\": " << std::setprecision(3) << elapsed_s << ",\n"
      << "  \"neighbor_evals\": " << total_evals << ",\n"
      << "  \"seed\": " << seed << "\n"
      << "}\n";
}

int main(int argc, char** argv) {
    int N = 68;
    int target_E = 0;
    int blocks = 256;
    int pop_K = 64;
    double time_limit = 60.0;
    uint64_t seed = 42;
    int epoch_gens = 120;
    int polish_gap = 24;
    int stop_on_target = 0;
    int stagnate_limit = 10;
    std::string out_path = "";
    std::string records_dir = "";
    bool do_selftest = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--selftest") do_selftest = true;
        else if (a == "-N" && i + 1 < argc) N = atoi(argv[++i]);
        else if (a == "--target" && i + 1 < argc) target_E = atoi(argv[++i]);
        else if (a == "--blocks" && i + 1 < argc) blocks = atoi(argv[++i]);
        else if (a == "--pop" && i + 1 < argc) pop_K = atoi(argv[++i]);
        else if (a == "--time" && i + 1 < argc) time_limit = atof(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = strtoull(argv[++i], nullptr, 10);
        else if (a == "--epoch-gens" && i + 1 < argc) epoch_gens = atoi(argv[++i]);
        else if (a == "--polish-gap" && i + 1 < argc) polish_gap = atoi(argv[++i]);
        else if (a == "--stop-on-target") stop_on_target = 1;
        else if (a == "--stagnate" && i + 1 < argc) stagnate_limit = atoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--records-dir" && i + 1 < argc) records_dir = argv[++i];
        else {
            fprintf(stderr, "Unknown arg: %s\n", a.c_str());
            return 1;
        }
    }

    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

    if (do_selftest) {
        printf("Running GPU selftest on %s (SM=%d, cc=%d.%d)...\n",
               prop.name, prop.multiProcessorCount, prop.major, prop.minor);
        int test_N = 120;
        SeqPack h_seq = {{0x0123456789ABCDEFULL, 0xFEDCBA9876543210ULL, 0ULL, 0ULL}};
        int *d_err, *d_two_err;
        CUDA_CHECK(cudaMalloc(&d_err, sizeof(int)));
        CUDA_CHECK(cudaMalloc(&d_two_err, sizeof(int)));
        CUDA_CHECK(cudaMemset(d_err, 0, sizeof(int)));
        CUDA_CHECK(cudaMemset(d_two_err, 0, sizeof(int)));

        selftest_kernel<128><<<1, 128>>>(test_N, h_seq, 5000, d_err, d_two_err);
        CUDA_CHECK(cudaDeviceSynchronize());

        int h_err = -1, h_two = -1;
        CUDA_CHECK(cudaMemcpy(&h_err, d_err, sizeof(int), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(&h_two, d_two_err, sizeof(int), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaFree(d_err));
        CUDA_CHECK(cudaFree(d_two_err));
        printf("Selftest N=%d, 5000 single flips + 2500 random 2-flips: C/E errors=%d, 2-flip errors=%d\n",
               test_N, h_err, h_two);
        return (h_err == 0 && h_two == 0) ? 0 : 1;
    }

    if (N < 4 || N > 256) {
        fprintf(stderr, "Error: N must be in [4, 256], got %d\n", N);
        return 1;
    }

    printf("Device: %s (SMs=%d, cc=%d.%d) | N=%d blocks=%d pop=%d epoch_gens=%d target=%d stop_on_target=%d seed=%llu\n",
           prop.name, prop.multiProcessorCount, prop.major, prop.minor,
           N, blocks, pop_K, epoch_gens, target_E, stop_on_target, (unsigned long long)seed);
    fflush(stdout);

    SeqPack* d_pop = nullptr;
    int32_t* d_popE = nullptr;
    SeqPack* d_island_best_seq = nullptr;
    int32_t* d_island_best_E = nullptr;
    int32_t* d_island_best_idx = nullptr;
    uint8_t* d_island_reseed_flag = nullptr;
    uint64_t* d_rng = nullptr;
    uint64_t* d_evals = nullptr;
    int* d_stop_flag = nullptr;

    CUDA_CHECK(cudaMalloc(&d_pop, (size_t)blocks * pop_K * sizeof(SeqPack)));
    CUDA_CHECK(cudaMalloc(&d_popE, (size_t)blocks * pop_K * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_island_best_seq, (size_t)blocks * sizeof(SeqPack)));
    CUDA_CHECK(cudaMalloc(&d_island_best_E, (size_t)blocks * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_island_best_idx, (size_t)blocks * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_island_reseed_flag, (size_t)blocks * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&d_rng, (size_t)blocks * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_evals, (size_t)blocks * sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_stop_flag, sizeof(int)));

    std::vector<uint64_t> h_rng(blocks);
    std::mt19937_64 host_rng(seed);
    for (int b = 0; b < blocks; ++b) {
        uint64_t r = host_rng();
        h_rng[b] = (r == 0) ? (uint64_t)(b + 1) * 0x9E3779B97F4A7C15ULL : r;
    }
    CUDA_CHECK(cudaMemcpy(d_rng, h_rng.data(), (size_t)blocks * sizeof(uint64_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_island_reseed_flag, 0, (size_t)blocks * sizeof(uint8_t)));
    CUDA_CHECK(cudaMemset(d_evals, 0, (size_t)blocks * sizeof(uint64_t)));
    CUDA_CHECK(cudaMemset(d_stop_flag, 0, sizeof(int)));

    std::vector<int32_t> h_ib_E(blocks, 1000000000);
    std::vector<int32_t> h_ib_idx(blocks, 0);
    std::vector<SeqPack> h_ib_seq(blocks);
    std::vector<uint8_t> h_reseed(blocks, 0);
    std::vector<uint64_t> h_evals(blocks, 0);

    std::vector<int32_t> prev_ib_E(blocks, 1000000000);
    std::vector<int> stag_cnt(blocks, 0);

    int global_best_E = 1000000000;
    SeqPack global_best_seq = {{0ULL, 0ULL, 0ULL, 0ULL}};

    auto t0 = std::chrono::steady_clock::now();
    int epoch = 0;
    uint64_t total_evals = 0;

    while (true) {
        auto now = std::chrono::steady_clock::now();
        double elapsed = std::chrono::duration<double>(now - t0).count();
        if (elapsed >= time_limit) break;

        int do_init = (epoch == 0) ? 1 : 0;
        if (N <= 128) {
            memetic_tabu_epoch_kernel<128><<<blocks, 128>>>(
                N, pop_K, epoch_gens, target_E, stop_on_target, polish_gap, do_init,
                d_pop, d_popE, d_island_best_seq, d_island_best_E, d_island_best_idx,
                d_island_reseed_flag, d_rng, d_evals, d_stop_flag);
        } else {
            memetic_tabu_epoch_kernel<256><<<blocks, 256>>>(
                N, pop_K, epoch_gens, target_E, stop_on_target, polish_gap, do_init,
                d_pop, d_popE, d_island_best_seq, d_island_best_E, d_island_best_idx,
                d_island_reseed_flag, d_rng, d_evals, d_stop_flag);
        }
        CUDA_CHECK(cudaDeviceSynchronize());

        CUDA_CHECK(cudaMemcpy(h_ib_E.data(), d_island_best_E, (size_t)blocks * sizeof(int32_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_ib_idx.data(), d_island_best_idx, (size_t)blocks * sizeof(int32_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_ib_seq.data(), d_island_best_seq, (size_t)blocks * sizeof(SeqPack), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_evals.data(), d_evals, (size_t)blocks * sizeof(uint64_t), cudaMemcpyDeviceToHost));

        total_evals = 0;
        for (int b = 0; b < blocks; ++b) total_evals += h_evals[b];

        now = std::chrono::steady_clock::now();
        elapsed = std::chrono::duration<double>(now - t0).count();

        bool improved_global = false;
        for (int b = 0; b < blocks; ++b) {
            if (h_ib_E[b] < global_best_E) {
                int exact_E = eval_labs_host(h_ib_seq[b], N);
                if (exact_E != h_ib_E[b]) {
                    fprintf(stderr, "ERROR: GPU/CPU energy mismatch at block %d: GPU=%d CPU=%d\n",
                            b, h_ib_E[b], exact_E);
                    return 2;
                }
                global_best_E = exact_E;
                global_best_seq = h_ib_seq[b];
                improved_global = true;
            }
        }

        if (improved_global) {
            double mf = (double)(N * N) / (2.0 * (double)global_best_E);
            double gevals_s = (elapsed > 1e-6) ? ((double)total_evals / elapsed / 1e9) : 0.0;
            printf("[ep %3d | %6.2fs | %.2f Geval/s] NEW BEST N=%d E=%d MF=%.5f hex=%s\n",
                   epoch, elapsed, gevals_s, N, global_best_E, mf, seq_to_hex_msb(global_best_seq, N).c_str());
            fflush(stdout);
            if (!out_path.empty()) {
                save_json(out_path, N, global_best_E, global_best_seq, elapsed, total_evals, seed);
            }
            if (!records_dir.empty() && global_best_E <= target_E) {
                std::ostringstream ss;
                ss << records_dir << "/record_N" << N << "_E" << global_best_E << "_s" << seed << ".json";
                save_json(ss.str(), N, global_best_E, global_best_seq, elapsed, total_evals, seed);
            }
        }

        if (stop_on_target && global_best_E <= target_E) {
            break;
        }

        // Migration & stagnation restarts
        std::fill(h_reseed.begin(), h_reseed.end(), 0);
        // Sort island indices by energy to pick strong donors
        std::vector<int> order(blocks);
        std::iota(order.begin(), order.end(), 0);
        std::sort(order.begin(), order.end(), [&](int a, int b) { return h_ib_E[a] < h_ib_E[b]; });

        for (int b = 0; b < blocks; ++b) {
            if (h_ib_E[b] < prev_ib_E[b]) {
                prev_ib_E[b] = h_ib_E[b];
                stag_cnt[b] = 0;
            } else {
                stag_cnt[b]++;
            }
            if (stag_cnt[b] >= stagnate_limit && b != order[0]) {
                stag_cnt[b] = 0;
                prev_ib_E[b] = 1000000000;
                if ((host_rng() & 1ULL) == 0ULL) {
                    // Fresh random population
                    h_reseed[b] = 1;
                } else {
                    // Restart around a random top-8 elite with strong perturbation
                    int donor = order[host_rng() % std::min(blocks, 8)];
                    SeqPack dseq = h_ib_seq[donor];
                    CUDA_CHECK(cudaMemcpy(d_pop + (size_t)b * pop_K, &dseq, sizeof(SeqPack), cudaMemcpyHostToDevice));
                    h_reseed[b] = 2;
                }
            }
        }

        // Ring + top-elite migration into ~15% of active (non-reseeded) islands
        int mig_count = std::max(1, blocks / 8);
        for (int m = 0; m < mig_count; ++m) {
            int dst = host_rng() % blocks;
            if (h_reseed[dst] != 0 || dst == order[0]) continue;
            int donor = (m % 2 == 0) ? order[host_rng() % std::min(blocks, 16)] : ((dst + blocks - 1) % blocks);
            if (h_ib_E[donor] < h_ib_E[dst]) {
                int slot = (int)(host_rng() % pop_K);
                if (slot == h_ib_idx[dst]) slot = (slot + 1) % pop_K;
                SeqPack dseq = h_ib_seq[donor];
                int32_t dE = h_ib_E[donor];
                CUDA_CHECK(cudaMemcpy(d_pop + (size_t)dst * pop_K + slot, &dseq, sizeof(SeqPack), cudaMemcpyHostToDevice));
                CUDA_CHECK(cudaMemcpy(d_popE + (size_t)dst * pop_K + slot, &dE, sizeof(int32_t), cudaMemcpyHostToDevice));
            }
        }

        CUDA_CHECK(cudaMemcpy(d_island_reseed_flag, h_reseed.data(), (size_t)blocks * sizeof(uint8_t), cudaMemcpyHostToDevice));
        epoch++;
    }

    auto end_t = std::chrono::steady_clock::now();
    double total_elapsed = std::chrono::duration<double>(end_t - t0).count();
    double mf = (double)(N * N) / (2.0 * (double)global_best_E);
    double gevals_s = (total_elapsed > 1e-6) ? ((double)total_evals / total_elapsed / 1e9) : 0.0;
    printf("DONE N=%d: best E=%d (MF=%.5f) in %.2fs, epochs=%d, %.3e neighbor evals (%.2f Geval/s)\n",
           N, global_best_E, mf, total_elapsed, epoch, (double)total_evals, gevals_s);
    if (!out_path.empty()) {
        save_json(out_path, N, global_best_E, global_best_seq, total_elapsed, total_evals, seed);
    }

    cudaFree(d_pop);
    cudaFree(d_popE);
    cudaFree(d_island_best_seq);
    cudaFree(d_island_best_E);
    cudaFree(d_island_best_idx);
    cudaFree(d_island_reseed_flag);
    cudaFree(d_rng);
    cudaFree(d_evals);
    cudaFree(d_stop_flag);
    return 0;
}
