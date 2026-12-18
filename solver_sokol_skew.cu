// GPU Parallel Self-Avoiding Walks (sokol_skew-style) + Memetic SAW
// for Skew-Symmetric LABS sequences of odd length L = 2*D - 1 (D <= 128, L <= 255).
// Stores only even autocorrelations C_even[m] = C_{2m} in shared memory (< 4 KB/block).

#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <chrono>
#include <fstream>
#include <iomanip>
#include <random>
#include <sstream>
#include <string>
#include <vector>

#define PAD_OFF 256
#define SPAD_LEN 768
#define BLOOM_WORDS 512  // 512 * 32 = 16,384 bits = 2 KB

#define CUDA_CHECK(call)                                                       \
    do {                                                                       \
        cudaError_t err__ = (call);                                            \
        if (err__ != cudaSuccess) {                                            \
            fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__,   \
                    cudaGetErrorString(err__));                                \
            exit(1);                                                           \
        }                                                                      \
    } while (0)

struct HalfPack {
    uint64_t w[2];  // Holds D <= 128 independent spins (L <= 255)
};

__device__ __forceinline__ uint64_t xorshift64(uint64_t& state) {
    uint64_t x = state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

__device__ __forceinline__ int rand_int(uint64_t& state, int lo, int hi) {
    uint64_t r = xorshift64(state);
    uint32_t span = (uint32_t)(hi - lo + 1);
    return lo + (int)((r >> 32) % span);
}

__device__ __forceinline__ float rand_float(uint64_t& state) {
    uint64_t r = xorshift64(state);
    return (float)((r >> 40) * (1.0 / 16777216.0));
}

__host__ __device__ __forceinline__ int get_hbit(const HalfPack& p, int i) {
    return (int)((p.w[i >> 6] >> (i & 63)) & 1ULL);
}

__host__ __device__ __forceinline__ void flip_hbit(HalfPack& p, int i) {
    p.w[i >> 6] ^= (1ULL << (i & 63));
}

__host__ __device__ __forceinline__ void mask_hpack(HalfPack& p, int D) {
    if (D <= 64) {
        if (D < 64) p.w[0] &= ((1ULL << D) - 1ULL);
        p.w[1] = 0ULL;
    } else if (D < 128) {
        p.w[1] &= ((1ULL << (D - 64)) - 1ULL);
    }
}

__device__ __forceinline__ uint64_t block_reduce_min_u64_128(
    uint64_t val, volatile uint64_t* warp_scratch) {
    const int tid = threadIdx.x;
    const int lane = tid & 31;
    const int wid = tid >> 5;
    for (int offset = 16; offset > 0; offset >>= 1) {
        uint64_t other = __shfl_down_sync(0xFFFFFFFFU, val, offset);
        if (other < val) val = other;
    }
    if (lane == 0) warp_scratch[wid] = val;
    __syncthreads();
    if (wid == 0) {
        uint64_t v = (lane < 4) ? warp_scratch[lane] : ~0ULL;
        for (int offset = 16; offset > 0; offset >>= 1) {
            uint64_t other = __shfl_down_sync(0xFFFFFFFFU, v, offset);
            if (other < v) v = other;
        }
        if (lane == 0) warp_scratch[0] = v;
    }
    __syncthreads();
    return warp_scratch[0];
}

__device__ __forceinline__ int block_reduce_sum_i32_128(
    int val, volatile int32_t* warp_scratch) {
    const int tid = threadIdx.x;
    const int lane = tid & 31;
    const int wid = tid >> 5;
    for (int offset = 16; offset > 0; offset >>= 1) {
        val += __shfl_down_sync(0xFFFFFFFFU, val, offset);
    }
    if (lane == 0) warp_scratch[wid] = val;
    __syncthreads();
    if (wid == 0) {
        int v = (lane < 4) ? warp_scratch[lane] : 0;
        for (int offset = 16; offset > 0; offset >>= 1) {
            v += __shfl_down_sync(0xFFFFFFFFU, v, offset);
        }
        if (lane == 0) warp_scratch[0] = v;
    }
    __syncthreads();
    return warp_scratch[0];
}

// Expand D independent bits into full skew-symmetric s_pad of length L = 2*D - 1,
// compute C_even[1..D-1] and exact energy E in parallel.
__device__ void init_skew_state(
    const HalfPack& hp,
    int D,
    const uint32_t* z_tbl,
    int8_t* s_pad,
    int16_t* C_even,
    volatile int32_t* red_i32,
    int& out_E,
    uint32_t& out_hash) {
    const int tid = threadIdx.x;
    const int L = 2 * D - 1;
    const int c = D - 1;

    for (int i = tid; i < SPAD_LEN; i += 128) s_pad[i] = 0;
    __syncthreads();

    if (tid < D) {
        int s_val = get_hbit(hp, tid) ? 1 : -1;
        s_pad[PAD_OFF + tid] = (int8_t)s_val;
        if (tid < c) {
            int j = c - tid;  // >= 1
            int mirror_val = (j & 1) ? -s_val : s_val;
            s_pad[PAD_OFF + L - 1 - tid] = (int8_t)mirror_val;
        }
    }
    __syncthreads();

    int my_c2 = 0;
    if (tid >= 1 && tid < D) {
        int m = tid;
        int lag = 2 * m;
        int sum = 0;
        for (int i = 0; i < L - lag; ++i) {
            sum += (int)s_pad[PAD_OFF + i] * (int)s_pad[PAD_OFF + i + lag];
        }
        C_even[m] = (int16_t)sum;
        my_c2 = sum * sum;
    }
    int total_E = block_reduce_sum_i32_128(my_c2, red_i32);
    if (tid == 0) {
        out_E = total_E;
        uint32_t h = 0x9E3779B9U;
        for (int p = 0; p < D; ++p) {
            if (get_hbit(hp, p)) h ^= z_tbl[p];
        }
        out_hash = h;
    }
    __syncthreads();
}

// Compute exact delta C_even[m] for moving independent coordinate p in [0..D-1]
__device__ __forceinline__ int compute_dc_skew(
    int p, int m, int D, int L, const int8_t* s_pad) {
    int lag = 2 * m;
    int c = D - 1;
    if (p == c) {
        int sc = (int)s_pad[PAD_OFF + c];
        int v = (int)s_pad[PAD_OFF + c - lag] + (int)s_pad[PAD_OFF + c + lag];
        return -2 * sc * v;
    } else {
        int i = p;
        int j = L - 1 - p;
        int si = (int)s_pad[PAD_OFF + i];
        int sj = (int)s_pad[PAD_OFF + j];
        int vi = (int)s_pad[PAD_OFF + i - lag] + (int)s_pad[PAD_OFF + i + lag];
        int vj = (int)s_pad[PAD_OFF + j - lag] + (int)s_pad[PAD_OFF + j + lag];
        int dc = -2 * (si * vi + sj * vj);
        if (lag == (j - i)) dc += 4 * si * sj;
        return dc;
    }
}

__device__ void apply_skew_flip_parallel(
    int p_star, int dE, int D, int8_t* s_pad, int16_t* C_even, int& cur_E) {
    const int tid = threadIdx.x;
    const int L = 2 * D - 1;
    const int c = D - 1;

    if (tid >= 1 && tid < D) {
        int dc = compute_dc_skew(p_star, tid, D, L, s_pad);
        C_even[tid] += (int16_t)dc;
    }
    __syncthreads();

    if (tid == 0) {
        s_pad[PAD_OFF + p_star] = (int8_t)(-s_pad[PAD_OFF + p_star]);
        if (p_star < c) {
            int j = L - 1 - p_star;
            s_pad[PAD_OFF + j] = (int8_t)(-s_pad[PAD_OFF + j]);
        }
        cur_E += dE;
    }
    __syncthreads();
}

__device__ __forceinline__ void store_spad_to_hpack(int D, const int8_t* s_pad, HalfPack& out) {
    out.w[0] = out.w[1] = 0ULL;
    for (int i = 0; i < D; ++i) {
        if (s_pad[PAD_OFF + i] > 0) out.w[i >> 6] |= (1ULL << (i & 63));
    }
}

__device__ __forceinline__ void bloom_clear_parallel(uint32_t* bloom) {
    const int tid = threadIdx.x;
    for (int i = tid; i < BLOOM_WORDS; i += 128) bloom[i] = 0U;
    __syncthreads();
}

__device__ __forceinline__ bool bloom_check(const uint32_t* bloom, uint32_t h) {
    uint32_t h1 = h & 16383U;
    uint32_t h2 = (h >> 14) & 16383U;
    return (((bloom[h1 >> 5] >> (h1 & 31)) & 1U) != 0U) &&
           (((bloom[h2 >> 5] >> (h2 & 31)) & 1U) != 0U);
}

__device__ __forceinline__ void bloom_insert(uint32_t* bloom, uint32_t h) {
    uint32_t h1 = h & 16383U;
    uint32_t h2 = (h >> 14) & 16383U;
    bloom[h1 >> 5] |= (1U << (h1 & 31));
    bloom[h2 >> 5] |= (1U << (h2 & 31));
}

// Run a single contiguous Self-Avoiding Walk (SAW) of length W steps
__device__ void run_saw_walk(
    int D, int W,
    const uint32_t* z_tbl,
    uint32_t* bloom,
    int8_t* s_pad,
    int16_t* C_even,
    volatile uint64_t* red_u64,
    int& cur_E,
    uint32_t& cur_hash,
    int& best_E_walk,
    HalfPack& best_hp_walk,
    uint64_t& rng,
    uint64_t& step_counter) {
    const int tid = threadIdx.x;
    const int L = 2 * D - 1;

    bloom_clear_parallel(bloom);
    if (tid == 0) bloom_insert(bloom, cur_hash);
    __syncthreads();

    for (int t = 1; t <= W; ++t) {
        uint64_t key = ~0ULL;
        if (tid < D) {
            int dE = 0;
            for (int m = 1; m < D; ++m) {
                int dc = compute_dc_skew(tid, m, D, L, s_pad);
                dE += dc * (2 * (int)C_even[m] + dc);
            }
            uint32_t nh = cur_hash ^ z_tbl[tid];
            bool seen = bloom_check(bloom, nh) && (cur_E + dE >= best_E_walk);

            uint64_t h = rng ^ ((uint64_t)tid * 0x9E3779B97F4A7C15ULL) ^ ((uint64_t)t * 0xBF58476D1CE4E5B9ULL);
            h ^= h >> 30;
            h *= 0xBF58476D1CE4E5B9ULL;
            h ^= h >> 27;
            uint32_t tie = (uint32_t)(h & 0xFFFFFFU);

            key = ((uint64_t)(seen ? 1ULL : 0ULL) << 62) |
                  ((uint64_t)(uint32_t)(dE + 100000000) << 32) |
                  ((uint64_t)tie << 8) | (uint64_t)tid;
        }
        uint64_t best_key = block_reduce_min_u64_128(key, red_u64);
        int p_star = (int)(best_key & 0xFFULL);
        int best_dE = (int)((uint32_t)((best_key >> 32) & 0x3FFFFFFFULL)) - 100000000;

        apply_skew_flip_parallel(p_star, best_dE, D, s_pad, C_even, cur_E);

        if (tid == 0) {
            cur_hash ^= z_tbl[p_star];
            bloom_insert(bloom, cur_hash);
            step_counter += (uint64_t)D;
            if (cur_E < best_E_walk) {
                best_E_walk = cur_E;
                store_spad_to_hpack(D, s_pad, best_hp_walk);
            }
        }
        __syncthreads();
    }
}

__global__ void sokol_skew_epoch_kernel(
    int L, int K, int walks_per_epoch, int target_E, int stop_on_target, int do_init,
    HalfPack* d_pop, int32_t* d_popE,
    HalfPack* d_island_best_hp, int32_t* d_island_best_E, int32_t* d_no_impr_walks,
    uint64_t* d_rng, uint64_t* d_evals, int* d_stop_flag) {
    const int bid = blockIdx.x;
    const int nblocks = gridDim.x;
    const int tid = threadIdx.x;
    const int D = (L + 1) / 2;

    // 75% Contiguous Restarting SAWs (sokol_skew style), 25% Skew Memetic SAW
    const bool is_memetic = (bid >= (3 * nblocks) / 4);

    __shared__ int8_t s_pad[SPAD_LEN];
    __shared__ int16_t C_even[128];
    __shared__ uint32_t z_tbl[128];
    __shared__ uint32_t bloom[BLOOM_WORDS];
    __shared__ uint64_t red_u64[8];
    __shared__ int32_t red_i32[8];

    __shared__ HalfPack s_start;
    __shared__ HalfPack s_best_walk;
    __shared__ int s_cur_E;
    __shared__ int s_best_E_walk;
    __shared__ int s_island_best_E;
    __shared__ int s_no_impr;
    __shared__ int s_walk_len;
    __shared__ uint32_t s_cur_hash;
    __shared__ int s_quit;
    __shared__ uint64_t s_rng;
    __shared__ uint64_t s_steps;

    if (tid < D) {
        uint64_t z = ((uint64_t)(tid + 1) * 0x9E3779B97F4A7C15ULL) ^ 0xD6E8FEB86659FD93ULL;
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z ^= (z >> 27);
        z_tbl[tid] = (uint32_t)(z ? z : 1U);
    }
    if (tid == 0) {
        s_rng = d_rng[bid];
        s_steps = 0;
        s_quit = 0;
        s_island_best_E = d_island_best_E[bid];
        s_no_impr = d_no_impr_walks[bid];
    }
    __syncthreads();

    HalfPack* pop = d_pop + (size_t)bid * K;
    int32_t* popE = d_popE + (size_t)bid * K;

    if (do_init) {
        if (tid == 0) {
            s_island_best_E = 1000000000;
            s_no_impr = 0;
        }
        __syncthreads();

        if (is_memetic) {
            for (int idx = 0; idx < K; ++idx) {
                if (tid == 0) {
                    HalfPack hp;
                    hp.w[0] = xorshift64(s_rng);
                    hp.w[1] = xorshift64(s_rng);
                    mask_hpack(hp, D);
                    s_start = hp;
                }
                __syncthreads();
                int E_val = 0;
                init_skew_state(s_start, D, z_tbl, s_pad, C_even, red_i32, E_val, s_cur_hash);
                if (tid == 0) {
                    pop[idx] = s_start;
                    popE[idx] = E_val;
                    if (E_val < s_island_best_E) {
                        s_island_best_E = E_val;
                        d_island_best_E[bid] = E_val;
                        d_island_best_hp[bid] = s_start;
                    }
                }
                __syncthreads();
            }
        } else {
            if (tid == 0) {
                HalfPack hp;
                hp.w[0] = xorshift64(s_rng);
                hp.w[1] = xorshift64(s_rng);
                mask_hpack(hp, D);
                s_start = hp;
            }
            __syncthreads();
            int E_val = 0;
            init_skew_state(s_start, D, z_tbl, s_pad, C_even, red_i32, E_val, s_cur_hash);
            if (tid == 0) {
                s_island_best_E = E_val;
                d_island_best_E[bid] = E_val;
                d_island_best_hp[bid] = s_start;
            }
            __syncthreads();
        }
    }

    if (!is_memetic) {
        for (int w = 0; w < walks_per_epoch; ++w) {
            if (tid == 0) {
                if (stop_on_target && (*d_stop_flag != 0)) {
                    s_quit = 1;
                } else {
                    if (s_no_impr >= 8 || rand_float(s_rng) < 0.30f) {
                        HalfPack hp;
                        hp.w[0] = xorshift64(s_rng);
                        hp.w[1] = xorshift64(s_rng);
                        mask_hpack(hp, D);
                        s_start = hp;
                        if (s_no_impr >= 8) s_no_impr = 0;
                    } else {
                        HalfPack hp = d_island_best_hp[bid];
                        int nflips = rand_int(s_rng, 2, 10);
                        for (int f = 0; f < nflips; ++f) flip_hbit(hp, rand_int(s_rng, 0, D - 1));
                        mask_hpack(hp, D);
                        s_start = hp;
                    }
                    s_walk_len = rand_int(s_rng, 4 * D, 10 * D);
                }
            }
            __syncthreads();
            if (s_quit) break;

            init_skew_state(s_start, D, z_tbl, s_pad, C_even, red_i32, s_cur_E, s_cur_hash);
            if (tid == 0) {
                s_best_E_walk = s_cur_E;
                s_best_walk = s_start;
            }
            __syncthreads();

            run_saw_walk(
                D, s_walk_len, z_tbl, bloom, s_pad, C_even, red_u64,
                s_cur_E, s_cur_hash, s_best_E_walk, s_best_walk, s_rng, s_steps);

            if (tid == 0) {
                if (s_best_E_walk < s_island_best_E) {
                    s_island_best_E = s_best_E_walk;
                    s_no_impr = 0;
                    d_island_best_E[bid] = s_best_E_walk;
                    d_island_best_hp[bid] = s_best_walk;
                    if (s_best_E_walk <= target_E && stop_on_target) {
                        atomicExch(d_stop_flag, 1);
                        s_quit = 1;
                    }
                } else {
                    s_no_impr++;
                }
            }
            __syncthreads();
            if (s_quit) break;
        }
    } else {
        // Memetic SAW over the D independent skew coordinates (2x walks of avg length ~3*D)
        const int mwalks = walks_per_epoch * 2;
        const float p_mut = 1.0f / (float)D;
        for (int w = 0; w < mwalks; ++w) {
            if (tid == 0) {
                if (stop_on_target && (*d_stop_flag != 0)) {
                    s_quit = 1;
                } else {
                    HalfPack child;
                    if (rand_float(s_rng) < 0.90f) {
                        int a1 = rand_int(s_rng, 0, K - 1);
                        int a2 = rand_int(s_rng, 0, K - 1);
                        int p1 = (popE[a1] <= popE[a2]) ? a1 : a2;
                        int b1 = rand_int(s_rng, 0, K - 1);
                        int b2 = rand_int(s_rng, 0, K - 1);
                        int p2 = (popE[b1] <= popE[b2]) ? b1 : b2;
                        if (p1 == p2) p2 = (p1 + 1) % K;
                        int cut = rand_int(s_rng, 1, D - 1);
                        child.w[0] = child.w[1] = 0ULL;
                        for (int i = 0; i < D; ++i) {
                            int bit = (i < cut) ? get_hbit(pop[p1], i) : get_hbit(pop[p2], i);
                            if (bit) child.w[i >> 6] |= (1ULL << (i & 63));
                        }
                    } else {
                        child = pop[rand_int(s_rng, 0, K - 1)];
                    }
                    for (int i = 0; i < D; ++i) {
                        if (rand_float(s_rng) < p_mut) flip_hbit(child, i);
                    }
                    mask_hpack(child, D);
                    s_start = child;
                    s_walk_len = rand_int(s_rng, 2 * D, 4 * D);
                }
            }
            __syncthreads();
            if (s_quit) break;

            init_skew_state(s_start, D, z_tbl, s_pad, C_even, red_i32, s_cur_E, s_cur_hash);
            if (tid == 0) {
                s_best_E_walk = s_cur_E;
                s_best_walk = s_start;
            }
            __syncthreads();

            run_saw_walk(
                D, s_walk_len, z_tbl, bloom, s_pad, C_even, red_u64,
                s_cur_E, s_cur_hash, s_best_E_walk, s_best_walk, s_rng, s_steps);

            if (tid == 0) {
                int rep = rand_int(s_rng, 0, K - 1);
                pop[rep] = s_best_walk;
                popE[rep] = s_best_E_walk;
                if (s_best_E_walk < s_island_best_E) {
                    s_island_best_E = s_best_E_walk;
                    d_island_best_E[bid] = s_best_E_walk;
                    d_island_best_hp[bid] = s_best_walk;
                    if (s_best_E_walk <= target_E && stop_on_target) {
                        atomicExch(d_stop_flag, 1);
                        s_quit = 1;
                    }
                }
            }
            __syncthreads();
            if (s_quit) break;
        }
    }

    if (tid == 0) {
        d_rng[bid] = s_rng;
        d_no_impr_walks[bid] = s_no_impr;
        d_evals[bid] += s_steps;
    }
}

// -------------------- Selftest Kernel (L=119 & L=247) --------------------
__global__ void sokol_skew_selftest_kernel(int L, HalfPack init_hp, int num_flips, int* d_errors) {
    const int tid = threadIdx.x;
    const int D = (L + 1) / 2;

    __shared__ int8_t s_pad[SPAD_LEN];
    __shared__ int16_t C_even[128];
    __shared__ uint32_t z_tbl[128];
    __shared__ int32_t red_i32[8];
    __shared__ int s_dE[128];
    __shared__ int cur_E;
    __shared__ uint32_t cur_hash;
    __shared__ int p_star;
    __shared__ uint64_t rng;

    if (tid < D) z_tbl[tid] = (uint32_t)(tid + 1);
    if (tid == 0) rng = 0xDEADBEEFCAFEBABEULL + (uint64_t)L;
    __syncthreads();

    init_skew_state(init_hp, D, z_tbl, s_pad, C_even, red_i32, cur_E, cur_hash);

    for (int step = 0; step < num_flips; ++step) {
        if (tid < D) {
            int dE = 0;
            for (int m = 1; m < D; ++m) {
                int dc = compute_dc_skew(tid, m, D, L, s_pad);
                dE += dc * (2 * (int)C_even[m] + dc);
            }
            s_dE[tid] = dE;
        }
        __syncthreads();
        if (tid == 0) p_star = rand_int(rng, 0, D - 1);
        __syncthreads();

        apply_skew_flip_parallel(p_star, s_dE[p_star], D, s_pad, C_even, cur_E);

        if (tid == 0 && (step < 50 || step % 100 == 0)) {
            int exact_E = 0;
            for (int k = 1; k < L; ++k) {
                int ck = 0;
                for (int i = 0; i < L - k; ++i) {
                    ck += (int)s_pad[PAD_OFF + i] * (int)s_pad[PAD_OFF + i + k];
                }
                if (k & 1) {
                    if (ck != 0) atomicAdd(d_errors, 1);  // Odd lags must vanish identically!
                } else {
                    if (ck != (int)C_even[k >> 1]) atomicAdd(d_errors, 1);
                }
                exact_E += ck * ck;
            }
            if (exact_E != cur_E) atomicAdd(d_errors, 1);
        }
        __syncthreads();
    }
}

// -------------------- Host Exact Full-Sequence Reconstruction & Verification --------------------
static std::vector<int> expand_skew_bits(const HalfPack& hp, int L) {
    int D = (L + 1) / 2;
    int c = D - 1;
    std::vector<int> s(L);
    for (int i = 0; i < D; ++i) {
        s[i] = get_hbit(hp, i) ? 1 : -1;
    }
    for (int i = 0; i < c; ++i) {
        int j = c - i;
        s[L - 1 - i] = (j & 1) ? -s[i] : s[i];
    }
    std::vector<int> bits(L);
    for (int i = 0; i < L; ++i) bits[i] = (s[i] > 0) ? 1 : 0;
    return bits;
}

static int eval_labs_full_host(const std::vector<int>& bits) {
    int L = (int)bits.size();
    std::vector<int> s(L);
    for (int i = 0; i < L; ++i) s[i] = bits[i] ? 1 : -1;
    int E = 0;
    for (int k = 1; k < L; ++k) {
        int ck = 0;
        for (int i = 0; i < L - k; ++i) ck += s[i] * s[i + k];
        E += ck * ck;
    }
    return E;
}

static std::string bits_to_bitstring_host(const std::vector<int>& bits) {
    std::string out(bits.size(), '0');
    for (size_t i = 0; i < bits.size(); ++i) out[i] = bits[i] ? '1' : '0';
    return out;
}

static std::string bits_to_hex_msb_host(const std::vector<int>& bits) {
    int L = (int)bits.size();
    int hex_len = (L + 3) / 4;
    std::string hx(hex_len, '0');
    for (int h = 0; h < hex_len; ++h) {
        int val = 0;
        for (int b = 0; b < 4; ++b) {
            int idx = h * 4 + b;
            int bit = (idx < L) ? bits[idx] : 0;
            val = (val << 1) | bit;
        }
        hx[h] = "0123456789ABCDEF"[val];
    }
    return hx;
}

static void save_json(const std::string& path, int L, int E, const std::vector<int>& bits,
                      double elapsed_s, uint64_t total_evals, uint64_t seed) {
    double mf = (double)(L * L) / (2.0 * (double)E);
    std::ofstream f(path);
    if (!f) return;
    f << "{\n"
      << "  \"N\": " << L << ",\n"
      << "  \"E\": " << E << ",\n"
      << "  \"MF\": " << std::fixed << std::setprecision(6) << mf << ",\n"
      << "  \"hex\": \"" << bits_to_hex_msb_host(bits) << "\",\n"
      << "  \"bitstring\": \"" << bits_to_bitstring_host(bits) << "\",\n"
      << "  \"elapsed_s\": " << std::setprecision(3) << elapsed_s << ",\n"
      << "  \"neighbor_evals\": " << total_evals << ",\n"
      << "  \"seed\": " << seed << ",\n"
      << "  \"skew_symmetric\": true\n"
      << "}\n";
}

int main(int argc, char** argv) {
    int L = 119;
    int target_E = 0;
    int blocks = 1536;
    int pop_K = 64;
    int walks_per_epoch = 12;
    double time_limit = 60.0;
    uint64_t seed = 42;
    int stop_on_target = 0;
    std::string out_path = "";
    std::string records_dir = "";
    bool do_selftest = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--selftest") do_selftest = true;
        else if ((a == "-L" || a == "-N") && i + 1 < argc) L = atoi(argv[++i]);
        else if (a == "--target" && i + 1 < argc) target_E = atoi(argv[++i]);
        else if (a == "--blocks" && i + 1 < argc) blocks = atoi(argv[++i]);
        else if (a == "--pop" && i + 1 < argc) pop_K = atoi(argv[++i]);
        else if (a == "--walks" && i + 1 < argc) walks_per_epoch = atoi(argv[++i]);
        else if (a == "--time" && i + 1 < argc) time_limit = atof(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = strtoull(argv[++i], nullptr, 10);
        else if (a == "--stop-on-target") stop_on_target = 1;
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        else if (a == "--records-dir" && i + 1 < argc) records_dir = argv[++i];
        else { fprintf(stderr, "Unknown arg: %s\n", a.c_str()); return 1; }
    }

    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

    if (do_selftest) {
        int* d_err;
        CUDA_CHECK(cudaMalloc(&d_err, sizeof(int)));
        CUDA_CHECK(cudaMemset(d_err, 0, sizeof(int)));
        HalfPack hp = {{0x0123456789ABCDEFULL, 0xFEDCBA9876543210ULL}};
        for (int test_L : {119, 247}) {
            HalfPack mhp = hp;
            mask_hpack(mhp, (test_L + 1) / 2);
            sokol_skew_selftest_kernel<<<1, 128>>>(test_L, mhp, 5000, d_err);
            CUDA_CHECK(cudaDeviceSynchronize());
        }
        int h_err = -1;
        CUDA_CHECK(cudaMemcpy(&h_err, d_err, sizeof(int), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaFree(d_err));
        printf("Sokol-Skew Selftest (L=119 & L=247, 5000 skew flips + C_odd==0): errors=%d\n", h_err);
        return (h_err == 0) ? 0 : 1;
    }

    if (L < 5 || (L % 2 == 0) || L > 255) {
        fprintf(stderr, "Error: L must be odd in [5, 255], got %d\n", L);
        return 1;
    }

    printf("Device: %s (SMs=%d) | SOKOL_SKEW L=%d (D=%d) blocks=%d walks=%d target=%d seed=%llu\n",
           prop.name, prop.multiProcessorCount, L, (L + 1) / 2, blocks, walks_per_epoch, target_E,
           (unsigned long long)seed);
    fflush(stdout);

    HalfPack *d_pop = nullptr, *d_island_best_hp = nullptr;
    int32_t *d_popE = nullptr, *d_island_best_E = nullptr, *d_no_impr = nullptr;
    uint64_t *d_rng = nullptr, *d_evals = nullptr;
    int *d_stop_flag = nullptr;

    CUDA_CHECK(cudaMalloc(&d_pop, (size_t)blocks * pop_K * sizeof(HalfPack)));
    CUDA_CHECK(cudaMalloc(&d_popE, (size_t)blocks * pop_K * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_island_best_hp, (size_t)blocks * sizeof(HalfPack)));
    CUDA_CHECK(cudaMalloc(&d_island_best_E, (size_t)blocks * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_no_impr, (size_t)blocks * sizeof(int32_t)));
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
    CUDA_CHECK(cudaMemset(d_evals, 0, (size_t)blocks * sizeof(uint64_t)));
    CUDA_CHECK(cudaMemset(d_stop_flag, 0, sizeof(int)));

    std::vector<int32_t> h_ib_E(blocks, 1000000000);
    std::vector<HalfPack> h_ib_hp(blocks);
    std::vector<uint64_t> h_evals(blocks, 0);

    int global_best_E = 1000000000;
    std::vector<int> global_best_bits;

    auto t0 = std::chrono::steady_clock::now();
    int epoch = 0;
    uint64_t total_evals = 0;

    while (true) {
        double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (elapsed >= time_limit) break;

        int do_init = (epoch == 0) ? 1 : 0;
        sokol_skew_epoch_kernel<<<blocks, 128>>>(
            L, pop_K, walks_per_epoch, target_E, stop_on_target, do_init,
            d_pop, d_popE, d_island_best_hp, d_island_best_E, d_no_impr,
            d_rng, d_evals, d_stop_flag);
        CUDA_CHECK(cudaDeviceSynchronize());

        CUDA_CHECK(cudaMemcpy(h_ib_E.data(), d_island_best_E, (size_t)blocks * sizeof(int32_t), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_ib_hp.data(), d_island_best_hp, (size_t)blocks * sizeof(HalfPack), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_evals.data(), d_evals, (size_t)blocks * sizeof(uint64_t), cudaMemcpyDeviceToHost));

        total_evals = 0;
        for (int b = 0; b < blocks; ++b) total_evals += h_evals[b];
        elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

        bool improved = false;
        for (int b = 0; b < blocks; ++b) {
            if (h_ib_E[b] < global_best_E) {
                std::vector<int> bits = expand_skew_bits(h_ib_hp[b], L);
                int exact_E = eval_labs_full_host(bits);
                if (exact_E != h_ib_E[b]) {
                    fprintf(stderr, "ERROR skew mismatch block %d: GPU=%d CPU=%d\n", b, h_ib_E[b], exact_E);
                    return 2;
                }
                global_best_E = exact_E;
                global_best_bits = std::move(bits);
                improved = true;
            }
        }
        if (improved) {
            double mf = (double)(L * L) / (2.0 * (double)global_best_E);
            double gevals_s = (elapsed > 1e-6) ? ((double)total_evals / elapsed / 1e9) : 0.0;
            printf("[ep %3d | %6.2fs | %.2f Geval/s] NEW SKEW BEST L=%d E=%d MF=%.5f hex=%s\n",
                   epoch, elapsed, gevals_s, L, global_best_E, mf, bits_to_hex_msb_host(global_best_bits).c_str());
            fflush(stdout);
            if (!out_path.empty()) save_json(out_path, L, global_best_E, global_best_bits, elapsed, total_evals, seed);
            if (!records_dir.empty() && target_E > 0 && global_best_E <= target_E) {
                std::ostringstream ss;
                ss << records_dir << "/sokol_record_L" << L << "_E" << global_best_E << ".json";
                save_json(ss.str(), L, global_best_E, global_best_bits, elapsed, total_evals, seed);
            }
        }
        if (stop_on_target && target_E > 0 && global_best_E <= target_E) break;
        epoch++;
    }

    double total_elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    double mf = (double)(L * L) / (2.0 * (double)global_best_E);
    double gevals_s = (total_elapsed > 1e-6) ? ((double)total_evals / total_elapsed / 1e9) : 0.0;
    printf("DONE SOKOL_SKEW L=%d: best E=%d (MF=%.5f) in %.2fs, epochs=%d, %.3e evals (%.2f Geval/s)\n",
           L, global_best_E, mf, total_elapsed, epoch, (double)total_evals, gevals_s);
    if (!out_path.empty()) save_json(out_path, L, global_best_E, global_best_bits, total_elapsed, total_evals, seed);

    cudaFree(d_pop); cudaFree(d_popE); cudaFree(d_island_best_hp);
    cudaFree(d_island_best_E); cudaFree(d_no_impr); cudaFree(d_rng);
    cudaFree(d_evals); cudaFree(d_stop_flag);
    return 0;
}
