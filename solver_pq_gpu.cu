// Engine A: GPU-Batched Unrestricted Priority-Queue Basin Flooding + Rotations
// + 2.14 GB On-GPU Lock-Free Hash Table for LABS (Bernasconi Model).
// Combines parallel neighborhood & structural rotation/shift expansion on GB10
// with O(1) energy-bucketed priority queue on Grace host.

#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <algorithm>
#include <chrono>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#define MAX_E_BUCKETS 32768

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

// -------------------- Bit-pack & 4-fold symmetry helpers --------------------
__host__ __device__ __forceinline__ int get_bit_hd(const SeqPack& p, int i) {
    return (int)((p.w[i >> 6] >> (i & 63)) & 1ULL);
}

__host__ __device__ __forceinline__ void flip_bit_hd(SeqPack& p, int i) {
    p.w[i >> 6] ^= (1ULL << (i & 63));
}

__host__ __device__ __forceinline__ void mask_unused_hd(SeqPack& p, int N) {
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

// Fast 4-fold symmetry normalization: fixes s[0] = +1 (bit 0 = 1) and s[1] = +1 (bit 1 = 1)
// using complementation (s_i -> -s_i) and alternating-sign (s_i -> (-1)^i s_i).
__host__ __device__ __forceinline__ SeqPack normalize_4fold(SeqPack p, int N) {
    if (get_bit_hd(p, 0) == 0) {
        p.w[0] = ~p.w[0];
        p.w[1] = ~p.w[1];
        p.w[2] = ~p.w[2];
        p.w[3] = ~p.w[3];
    }
    if (N >= 2 && get_bit_hd(p, 1) == 0) {
        const uint64_t alt = 0xAAAAAAAAAAAAAAAAULL;
        p.w[0] ^= alt;
        p.w[1] ^= alt;
        p.w[2] ^= alt;
        p.w[3] ^= alt;
    }
    mask_unused_hd(p, N);
    return p;
}

__host__ __device__ __forceinline__ uint64_t splitmix64(uint64_t x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}

__host__ __device__ __forceinline__ uint64_t seq_hash64(const SeqPack& p, int N) {
    int words = (N + 63) >> 6;
    uint64_t h = (uint64_t)N * 0xD6E8FEB86659FD93ULL;
    for (int m = 0; m < words; ++m) {
        h = splitmix64(h ^ p.w[m]);
    }
    if (h == 0ULL) h = 1ULL;  // 0ULL is reserved for empty slot
    return h;
}

// Structural move: m in [0..7] circular shifts, m in [8..11] boundary indels
__host__ __device__ __forceinline__ SeqPack structural_move(const SeqPack& in, int N, int m) {
    SeqPack out = {{0ULL, 0ULL, 0ULL, 0ULL}};
    if (m < 4) {
        // Left circular shift by k = m + 1
        int k = m + 1;
        for (int i = 0; i < N; ++i) {
            int src = (i + k) % N;
            if (get_bit_hd(in, src)) out.w[i >> 6] |= (1ULL << (i & 63));
        }
    } else if (m < 8) {
        // Right circular shift by k = (m - 4) + 1
        int k = (m - 4) + 1;
        for (int i = 0; i < N; ++i) {
            int src = (i - k + N) % N;
            if (get_bit_hd(in, src)) out.w[i >> 6] |= (1ULL << (i & 63));
        }
    } else if (m == 8 || m == 9) {
        // Drop left bit (0), append 0 or 1 at right (N-1)
        int app = (m == 9) ? 1 : 0;
        for (int i = 0; i < N - 1; ++i) {
            if (get_bit_hd(in, i + 1)) out.w[i >> 6] |= (1ULL << (i & 63));
        }
        if (app) out.w[(N - 1) >> 6] |= (1ULL << ((N - 1) & 63));
    } else {
        // Drop right bit (N-1), prepend 0 or 1 at left (0)
        int pre = (m == 11) ? 1 : 0;
        if (pre) out.w[0] |= 1ULL;
        for (int i = 1; i < N; ++i) {
            if (get_bit_hd(in, i - 1)) out.w[i >> 6] |= (1ULL << (i & 63));
        }
    }
    mask_unused_hd(out, N);
    return out;
}

// Lock-free linear-probing GPU hash insertion
__device__ __forceinline__ bool gpu_hash_insert(
    uint64_t* d_hash,
    uint64_t hash_mask,
    uint64_t h,
    uint64_t* d_hash_entries) {
    uint64_t slot = h & hash_mask;
    for (int probe = 0; probe < 12; ++probe) {
        uint64_t idx = (slot + (uint64_t)probe) & hash_mask;
        uint64_t cur = d_hash[idx];
        if (cur == h) return false;
        if (cur == 0ULL) {
            uint64_t old = (uint64_t)atomicCAS(
                (unsigned long long*)(d_hash + idx), 0ULL, (unsigned long long)h);
            if (old == 0ULL) {
                atomicAdd((unsigned long long*)d_hash_entries, 1ULL);
                return true;
            }
            if (old == h) return false;
        }
    }
    return false;
}

// -------------------- Block-wide parallel helpers --------------------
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

template <int MAX_N>
__device__ void init_state_from_pack(
    const SeqPack& seq,
    int N,
    int8_t* s_pad,
    int16_t* C,
    volatile int32_t* red_i32,
    int& out_E) {
    const int tid = threadIdx.x;
    for (int i = tid; i < 3 * MAX_N; i += MAX_N) {
        s_pad[i] = 0;
    }
    __syncthreads();

    if (tid < N) {
        s_pad[MAX_N + tid] = get_bit_hd(seq, tid) ? (int8_t)1 : (int8_t)-1;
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

// Pre-insert initial seeds into GPU hash table
__global__ void seed_hash_init_kernel(
    int N,
    const SeqPack* d_init_seq,
    int count,
    uint64_t* d_hash,
    uint64_t hash_mask,
    uint64_t* d_hash_entries) {
    int idx = blockIdx.x * blockDim.x + threadIdx.x;
    if (idx < count) {
        SeqPack norm = normalize_4fold(d_init_seq[idx], N);
        gpu_hash_insert(d_hash, hash_mask, seq_hash64(norm, N), d_hash_entries);
    }
}

// Main batched Priority-Queue neighborhood + structural expansion kernel
template <int MAX_N>
__global__ void pq_expand_batch_kernel(
    int N,
    int batch_size,
    int E_cutoff,
    int rot_cutoff,
    const SeqPack* d_in_seq,
    uint64_t* d_hash,
    uint64_t hash_mask,
    uint64_t* d_hash_entries,
    int32_t* d_out_E,
    SeqPack* d_out_seq,
    uint32_t* d_out_count,
    uint32_t max_out,
    uint64_t* d_total_evals) {
    const int bid = blockIdx.x;
    const int tid = threadIdx.x;
    if (bid >= batch_size) return;

    __shared__ int8_t s_pad[3 * MAX_N];
    __shared__ int16_t C[MAX_N];
    __shared__ int32_t red_i32[16];
    __shared__ SeqPack s_piv;
    __shared__ SeqPack s_cand;
    __shared__ int s_cur_E;
    __shared__ int s_cand_E;

    if (tid == 0) {
        s_piv = d_in_seq[bid];
    }
    __syncthreads();

    init_state_from_pack<MAX_N>(s_piv, N, s_pad, C, red_i32, s_cur_E);

    // Part 1: Evaluate all N single-flips in parallel
    if (tid < N) {
        int sp = (int)s_pad[MAX_N + tid];
        int sum = 0;
        #pragma unroll 4
        for (int k = 1; k < N; ++k) {
            int v = (int)s_pad[MAX_N + tid - k] + (int)s_pad[MAX_N + tid + k];
            sum += v * (v - sp * (int)C[k]);
        }
        int new_E = s_cur_E + 4 * sum;
        if (new_E <= E_cutoff) {
            SeqPack cand = s_piv;
            flip_bit_hd(cand, tid);
            cand = normalize_4fold(cand, N);
            uint64_t h = seq_hash64(cand, N);
            if (gpu_hash_insert(d_hash, hash_mask, h, d_hash_entries)) {
                uint32_t pos = atomicAdd(d_out_count, 1U);
                if (pos < max_out) {
                    d_out_E[pos] = new_E;
                    d_out_seq[pos] = cand;
                }
            }
        }
    }
    if (tid == 0) {
        atomicAdd((unsigned long long*)d_total_evals, (unsigned long long)N);
    }
    __syncthreads();

    // Part 2: If pivot is close to best energy, expand 12 rotations + boundary indels
    if (s_cur_E <= rot_cutoff) {
        for (int m = 0; m < 12; ++m) {
            if (tid == 0) {
                s_cand = structural_move(s_piv, N, m);
            }
            __syncthreads();

            init_state_from_pack<MAX_N>(s_cand, N, s_pad, C, red_i32, s_cand_E);

            if (tid == 0) {
                atomicAdd((unsigned long long*)d_total_evals, 1ULL);
                if (s_cand_E <= E_cutoff) {
                    SeqPack norm = normalize_4fold(s_cand, N);
                    uint64_t h = seq_hash64(norm, N);
                    if (gpu_hash_insert(d_hash, hash_mask, h, d_hash_entries)) {
                        uint32_t pos = atomicAdd(d_out_count, 1U);
                        if (pos < max_out) {
                            d_out_E[pos] = s_cand_E;
                            d_out_seq[pos] = norm;
                        }
                    }
                }
            }
            __syncthreads();
        }
    }
}

// -------------------- Selftest Kernel (Single + 12 Rotations/Indels) --------------------
template <int MAX_N>
__global__ void pq_selftest_kernel(
    int N,
    const SeqPack* d_in_seq,
    int num_seqs,
    int* d_errors) {
    int bid = blockIdx.x;
    int tid = threadIdx.x;
    if (bid >= num_seqs) return;

    __shared__ int8_t s_pad[3 * MAX_N];
    __shared__ int16_t C[MAX_N];
    __shared__ int32_t red_i32[16];
    __shared__ SeqPack s_piv;
    __shared__ SeqPack s_cand;
    __shared__ int s_cur_E;
    __shared__ int s_cand_E;
    __shared__ int s_dE[MAX_N];

    if (tid == 0) s_piv = d_in_seq[bid];
    __syncthreads();

    init_state_from_pack<MAX_N>(s_piv, N, s_pad, C, red_i32, s_cur_E);

    auto brute_E_host_like = [&](const SeqPack& q) -> int {
        int sumE = 0;
        for (int k = 1; k < N; ++k) {
            int ck = 0;
            for (int i = 0; i < N - k; ++i) {
                int si = get_bit_hd(q, i) ? 1 : -1;
                int sj = get_bit_hd(q, i + k) ? 1 : -1;
                ck += si * sj;
            }
            sumE += ck * ck;
        }
        return sumE;
    };

    // Check 4-fold invariance on thread 0
    if (tid == 0) {
        if (brute_E_host_like(s_piv) != s_cur_E) atomicAdd(d_errors, 1);
        SeqPack norm = normalize_4fold(s_piv, N);
        if (get_bit_hd(norm, 0) != 1 || (N >= 2 && get_bit_hd(norm, 1) != 1)) atomicAdd(d_errors, 1);
        if (brute_E_host_like(norm) != s_cur_E) atomicAdd(d_errors, 1);
    }

    // Check all N single flips
    if (tid < N) {
        int sp = (int)s_pad[MAX_N + tid];
        int sum = 0;
        for (int k = 1; k < N; ++k) {
            int v = (int)s_pad[MAX_N + tid - k] + (int)s_pad[MAX_N + tid + k];
            sum += v * (v - sp * (int)C[k]);
        }
        s_dE[tid] = 4 * sum;
    }
    __syncthreads();

    if (tid == 0) {
        for (int p = 0; p < N; ++p) {
            SeqPack flipped = s_piv;
            flip_bit_hd(flipped, p);
            int exact = brute_E_host_like(flipped);
            if (exact != s_cur_E + s_dE[p]) atomicAdd(d_errors, 1);
        }
    }
    __syncthreads();

    // Check all 12 rotations + boundary indels
    for (int m = 0; m < 12; ++m) {
        if (tid == 0) s_cand = structural_move(s_piv, N, m);
        __syncthreads();
        init_state_from_pack<MAX_N>(s_cand, N, s_pad, C, red_i32, s_cand_E);
        if (tid == 0) {
            int exact = brute_E_host_like(s_cand);
            if (exact != s_cand_E) atomicAdd(d_errors, 1);
            int exact_n = brute_E_host_like(normalize_4fold(s_cand, N));
            if (exact_n != s_cand_E) atomicAdd(d_errors, 1);
        }
        __syncthreads();
    }
}

// -------------------- Host Helpers & Fast Local Polish --------------------
static int eval_labs_host(const SeqPack& seq, int N) {
    int s[256];
    for (int i = 0; i < N; ++i) s[i] = get_bit_hd(seq, i) ? 1 : -1;
    int E = 0;
    for (int k = 1; k < N; ++k) {
        int ck = 0;
        for (int i = 0; i < N - k; ++i) ck += s[i] * s[i + k];
        E += ck * ck;
    }
    return E;
}

static void host_steepest_1_2_polish(SeqPack& seq, int& E_out, int N) {
    int s[256];
    int C[256];
    for (int i = 0; i < N; ++i) s[i] = get_bit_hd(seq, i) ? 1 : -1;
    int cur_E = 0;
    for (int k = 1; k < N; ++k) {
        int ck = 0;
        for (int i = 0; i < N - k; ++i) ck += s[i] * s[i + k];
        C[k] = ck;
        cur_E += ck * ck;
    }

    auto apply1 = [&](int p) {
        int sp = s[p];
        int dE = 0;
        for (int k = 1; k < N; ++k) {
            int v = (p >= k ? s[p - k] : 0) + (p + k < N ? s[p + k] : 0);
            if (v) {
                dE += v * (v - sp * C[k]);
                C[k] -= 2 * sp * v;
            }
        }
        s[p] = -sp;
        cur_E += 4 * dE;
    };

    while (true) {
        // 1-flip descent
        int best_dE = 0, best_p = -1;
        for (int p = 0; p < N; ++p) {
            int sp = s[p], sum = 0;
            for (int k = 1; k < N; ++k) {
                int v = (p >= k ? s[p - k] : 0) + (p + k < N ? s[p + k] : 0);
                sum += v * (v - sp * C[k]);
            }
            if (4 * sum < best_dE) {
                best_dE = 4 * sum;
                best_p = p;
            }
        }
        if (best_p >= 0) {
            apply1(best_p);
            continue;
        }
        // 2-flip descent
        int best_2dE = 0, bi = -1, bj = -1;
        for (int i = 0; i < N - 1; ++i) {
            for (int j = i + 1; j < N; ++j) {
                int si = s[i], sj = s[j], diff = j - i;
                int dE = 0;
                for (int k = 1; k < N; ++k) {
                    int vi = (i >= k ? s[i - k] : 0) + (i + k < N ? s[i + k] : 0);
                    int vj = (j >= k ? s[j - k] : 0) + (j + k < N ? s[j + k] : 0);
                    int dc = -2 * (si * vi + sj * vj);
                    if (k == diff) dc += 4 * si * sj;
                    dE += dc * (2 * C[k] + dc);
                }
                if (dE < best_2dE) {
                    best_2dE = dE;
                    bi = i;
                    bj = j;
                }
            }
        }
        if (bi >= 0) {
            apply1(bi);
            apply1(bj);
        } else {
            break;
        }
    }

    SeqPack out = {{0ULL, 0ULL, 0ULL, 0ULL}};
    for (int i = 0; i < N; ++i) {
        if (s[i] > 0) out.w[i >> 6] |= (1ULL << (i & 63));
    }
    out = normalize_4fold(out, N);
    E_out = eval_labs_host(out, N);
    seq = out;
}

static std::string seq_to_bitstring(const SeqPack& seq, int N) {
    std::string out(N, '0');
    for (int i = 0; i < N; ++i) out[i] = get_bit_hd(seq, i) ? '1' : '0';
    return out;
}

static std::string seq_to_hex_msb(const SeqPack& seq, int N) {
    int hex_len = (N + 3) / 4;
    std::string hx(hex_len, '0');
    for (int h = 0; h < hex_len; ++h) {
        int val = 0;
        for (int b = 0; b < 4; ++b) {
            int idx = h * 4 + b;
            int bit = (idx < N) ? get_bit_hd(seq, idx) : 0;
            val = (val << 1) | bit;
        }
        hx[h] = "0123456789ABCDEF"[val];
    }
    return hx;
}

static bool bitstring_to_seqpack(const std::string& str, int N, SeqPack& out) {
    std::string clean;
    clean.reserve(N);
    for (char c : str) {
        if (c == '0' || c == '1') clean.push_back(c);
    }
    if ((int)clean.size() != N) return false;
    out = {{0ULL, 0ULL, 0ULL, 0ULL}};
    for (int i = 0; i < N; ++i) {
        if (clean[i] == '1') out.w[i >> 6] |= (1ULL << (i & 63));
    }
    return true;
}

static void save_json(const std::string& path, int N, int E, const SeqPack& seq,
                      double elapsed_s, uint64_t total_evals, uint64_t unique_states) {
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
      << "  \"unique_states\": " << unique_states << "\n"
      << "}\n";
}

int main(int argc, char** argv) {
    int N = 116;
    int target_E = 0;
    int batch = 1024;
    int hash_bits = 28;
    int rot_window = 60;
    int window = 180;
    size_t max_queue = 4000000;
    double time_limit = 60.0;
    std::string seeds_file = "";
    std::string out_path = "";
    std::string records_dir = "";
    bool do_selftest = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--selftest") do_selftest = true;
        else if (a == "-N" && i + 1 < argc) N = atoi(argv[++i]);
        else if (a == "--target" && i + 1 < argc) target_E = atoi(argv[++i]);
        else if (a == "--batch" && i + 1 < argc) batch = atoi(argv[++i]);
        else if (a == "--hash-bits" && i + 1 < argc) hash_bits = atoi(argv[++i]);
        else if (a == "--rot-window" && i + 1 < argc) rot_window = atoi(argv[++i]);
        else if (a == "--window" && i + 1 < argc) window = atoi(argv[++i]);
        else if (a == "--max-queue" && i + 1 < argc) max_queue = strtoull(argv[++i], nullptr, 10);
        else if (a == "--time" && i + 1 < argc) time_limit = atof(argv[++i]);
        else if (a == "--seeds-file" && i + 1 < argc) seeds_file = argv[++i];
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
        printf("Running GPU PQ selftest on %s (SM=%d, cc=%d.%d)...\n",
               prop.name, prop.multiProcessorCount, prop.major, prop.minor);
        int* d_err;
        CUDA_CHECK(cudaMalloc(&d_err, sizeof(int)));
        CUDA_CHECK(cudaMemset(d_err, 0, sizeof(int)));

        for (int test_N : {114, 139}) {
            std::vector<SeqPack> seqs(20);
            uint64_t s = 0xCAFEBABE12345678ULL + test_N;
            for (int k = 0; k < 20; ++k) {
                SeqPack sp = {{0ULL, 0ULL, 0ULL, 0ULL}};
                for (int m = 0; m < 4; ++m) {
                    s = splitmix64(s);
                    sp.w[m] = s;
                }
                mask_unused_hd(sp, test_N);
                seqs[k] = sp;
            }
            SeqPack* d_s;
            CUDA_CHECK(cudaMalloc(&d_s, seqs.size() * sizeof(SeqPack)));
            CUDA_CHECK(cudaMemcpy(d_s, seqs.data(), seqs.size() * sizeof(SeqPack), cudaMemcpyHostToDevice));
            if (test_N <= 128)
                pq_selftest_kernel<128><<<(int)seqs.size(), 128>>>(test_N, d_s, (int)seqs.size(), d_err);
            else
                pq_selftest_kernel<256><<<(int)seqs.size(), 256>>>(test_N, d_s, (int)seqs.size(), d_err);
            CUDA_CHECK(cudaDeviceSynchronize());
            CUDA_CHECK(cudaFree(d_s));
        }

        int h_err = -1;
        CUDA_CHECK(cudaMemcpy(&h_err, d_err, sizeof(int), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaFree(d_err));
        printf("PQ Selftest N=114 & N=139 (4-fold + all N flips + 12 rotations/indels x 20 seqs): errors=%d\n", h_err);
        return (h_err == 0) ? 0 : 1;
    }

    if (N < 4 || N > 256) {
        fprintf(stderr, "Error: N must be in [4, 256], got %d\n", N);
        return 1;
    }

    // Allocate massive on-GPU hash table
    uint64_t hash_size = 1ULL << hash_bits;
    uint64_t hash_mask = hash_size - 1ULL;
    uint64_t* d_hash = nullptr;
    while (hash_bits >= 24) {
        hash_size = 1ULL << hash_bits;
        hash_mask = hash_size - 1ULL;
        cudaError_t err = cudaMalloc(&d_hash, hash_size * sizeof(uint64_t));
        if (err == cudaSuccess) break;
        d_hash = nullptr;
        hash_bits--;
    }
    if (!d_hash) {
        fprintf(stderr, "Failed to allocate GPU hash table\n");
        return 1;
    }
    CUDA_CHECK(cudaMemset(d_hash, 0, hash_size * sizeof(uint64_t)));

    const uint32_t max_out = (uint32_t)batch * (uint32_t)(N + 16);
    SeqPack* d_in_seq = nullptr;
    int32_t* d_out_E = nullptr;
    SeqPack* d_out_seq = nullptr;
    uint32_t* d_out_count = nullptr;
    uint64_t* d_hash_entries = nullptr;
    uint64_t* d_total_evals = nullptr;

    CUDA_CHECK(cudaMalloc(&d_in_seq, (size_t)batch * sizeof(SeqPack)));
    CUDA_CHECK(cudaMalloc(&d_out_E, (size_t)max_out * sizeof(int32_t)));
    CUDA_CHECK(cudaMalloc(&d_out_seq, (size_t)max_out * sizeof(SeqPack)));
    CUDA_CHECK(cudaMalloc(&d_out_count, sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_hash_entries, sizeof(uint64_t)));
    CUDA_CHECK(cudaMalloc(&d_total_evals, sizeof(uint64_t)));
    CUDA_CHECK(cudaMemset(d_hash_entries, 0, sizeof(uint64_t)));
    CUDA_CHECK(cudaMemset(d_total_evals, 0, sizeof(uint64_t)));

    printf("Device: %s (SMs=%d) | PQ_GPU N=%d batch=%d hash=2^%d (%.2f GB) window=%d rot_win=%d target=%d\n",
           prop.name, prop.multiProcessorCount, N, batch, hash_bits,
           (double)(hash_size * sizeof(uint64_t)) / (1024.0 * 1024.0 * 1024.0),
           window, rot_window, target_E);
    fflush(stdout);

    // Host O(1) Bucket Priority Queue
    std::vector<std::vector<SeqPack>> buckets(MAX_E_BUCKETS);
    size_t queue_size = 0;
    int min_E = MAX_E_BUCKETS - 1;
    int max_E = 0;

    int global_best_E = 1000000000;
    SeqPack global_best_seq = {{0ULL, 0ULL, 0ULL, 0ULL}};

    auto push_bucket = [&](int e, const SeqPack& seq) {
        if (e < 0 || e >= MAX_E_BUCKETS) return;
        buckets[e].push_back(seq);
        queue_size++;
        if (e < min_E) min_E = e;
        if (e > max_E) max_E = e;
    };

    std::vector<SeqPack> seed_list;
    if (!seeds_file.empty()) {
        std::ifstream sf(seeds_file);
        std::string line;
        while (std::getline(sf, line)) {
            SeqPack sp;
            if (bitstring_to_seqpack(line, N, sp)) {
                sp = normalize_4fold(sp, N);
                int e = eval_labs_host(sp, N);
                seed_list.push_back(sp);
                push_bucket(e, sp);
                if (e < global_best_E) {
                    global_best_E = e;
                    global_best_seq = sp;
                }
            }
        }
    }
    if (seed_list.empty()) {
        uint64_t s = 0x9E3779B97F4A7C15ULL + N;
        for (int k = 0; k < 64; ++k) {
            SeqPack sp = {{0ULL, 0ULL, 0ULL, 0ULL}};
            for (int m = 0; m < 4; ++m) { s = splitmix64(s); sp.w[m] = s; }
            sp = normalize_4fold(sp, N);
            int e = eval_labs_host(sp, N);
            seed_list.push_back(sp);
            push_bucket(e, sp);
            if (e < global_best_E) {
                global_best_E = e;
                global_best_seq = sp;
            }
        }
    }

    // Polish initial best on host too
    {
        SeqPack pol = global_best_seq;
        int pol_E = global_best_E;
        host_steepest_1_2_polish(pol, pol_E, N);
        if (pol_E < global_best_E) {
            global_best_E = pol_E;
            global_best_seq = pol;
            seed_list.push_back(pol);
            push_bucket(pol_E, pol);
        }
    }

    // Register initial seeds in GPU hash table
    if (!seed_list.empty()) {
        SeqPack* d_tmp = nullptr;
        CUDA_CHECK(cudaMalloc(&d_tmp, seed_list.size() * sizeof(SeqPack)));
        CUDA_CHECK(cudaMemcpy(d_tmp, seed_list.data(), seed_list.size() * sizeof(SeqPack), cudaMemcpyHostToDevice));
        int tpb = 256;
        int blk = ((int)seed_list.size() + tpb - 1) / tpb;
        seed_hash_init_kernel<<<blk, tpb>>>(N, d_tmp, (int)seed_list.size(), d_hash, hash_mask, d_hash_entries);
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaFree(d_tmp));
    }

    {
        double mf0 = (double)(N * N) / (2.0 * (double)global_best_E);
        printf("[seed init] N=%d E=%d MF=%.5f hex=%s (seeds=%zu)\n",
               N, global_best_E, mf0, seq_to_hex_msb(global_best_seq, N).c_str(), seed_list.size());
        fflush(stdout);
        if (!out_path.empty()) save_json(out_path, N, global_best_E, global_best_seq, 0.0, 0, seed_list.size());
        if (!records_dir.empty() && global_best_E <= target_E) {
            std::ostringstream ss;
            ss << records_dir << "/pq_record_N" << N << "_E" << global_best_E << ".json";
            save_json(ss.str(), N, global_best_E, global_best_seq, 0.0, 0, seed_list.size());
        }
    }

    std::vector<SeqPack> h_in_seq(batch);
    std::vector<int32_t> h_out_E(max_out);
    std::vector<SeqPack> h_out_seq(max_out);

    auto t0 = std::chrono::steady_clock::now();
    uint64_t step_batches = 0;
    uint64_t unique_states = 0;
    uint64_t total_evals = 0;

    while (queue_size > 0) {
        auto now = std::chrono::steady_clock::now();
        double elapsed = std::chrono::duration<double>(now - t0).count();
        if (elapsed >= time_limit) break;

        // Pop up to `batch` lowest-energy items
        int cur_batch = 0;
        while (cur_batch < batch && queue_size > 0) {
            while (min_E < MAX_E_BUCKETS && buckets[min_E].empty()) min_E++;
            if (min_E >= MAX_E_BUCKETS) break;
            auto& bvec = buckets[min_E];
            while (!bvec.empty() && cur_batch < batch) {
                h_in_seq[cur_batch++] = bvec.back();
                bvec.pop_back();
                queue_size--;
            }
        }
        if (cur_batch == 0) break;

        // Dynamic energy cutoff
        int e_cutoff = global_best_E + window;
        if (queue_size >= max_queue / 2) {
            e_cutoff = std::min(e_cutoff, max_E);
        }
        int rot_cutoff = global_best_E + rot_window;

        CUDA_CHECK(cudaMemcpy(d_in_seq, h_in_seq.data(), (size_t)cur_batch * sizeof(SeqPack), cudaMemcpyHostToDevice));
        CUDA_CHECK(cudaMemset(d_out_count, 0, sizeof(uint32_t)));

        if (N <= 128) {
            pq_expand_batch_kernel<128><<<cur_batch, 128>>>(
                N, cur_batch, e_cutoff, rot_cutoff, d_in_seq,
                d_hash, hash_mask, d_hash_entries,
                d_out_E, d_out_seq, d_out_count, max_out, d_total_evals);
        } else {
            pq_expand_batch_kernel<256><<<cur_batch, 256>>>(
                N, cur_batch, e_cutoff, rot_cutoff, d_in_seq,
                d_hash, hash_mask, d_hash_entries,
                d_out_E, d_out_seq, d_out_count, max_out, d_total_evals);
        }

        uint32_t out_count = 0;
        CUDA_CHECK(cudaMemcpy(&out_count, d_out_count, sizeof(uint32_t), cudaMemcpyDeviceToHost));
        uint32_t fetch = std::min(out_count, max_out);
        if (fetch > 0) {
            CUDA_CHECK(cudaMemcpy(h_out_E.data(), d_out_E, (size_t)fetch * sizeof(int32_t), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(h_out_seq.data(), d_out_seq, (size_t)fetch * sizeof(SeqPack), cudaMemcpyDeviceToHost));
        }

        bool new_best = false;
        for (uint32_t i = 0; i < fetch; ++i) {
            int ce = h_out_E[i];
            if (ce < global_best_E) {
                int exact_E = eval_labs_host(h_out_seq[i], N);
                if (exact_E != ce) {
                    fprintf(stderr, "ERROR: PQ GPU/CPU energy mismatch: GPU=%d CPU=%d\n", ce, exact_E);
                    return 2;
                }
                global_best_E = exact_E;
                global_best_seq = h_out_seq[i];
                new_best = true;
                // Also run fast 1+2-flip polish on the newly found champion
                SeqPack pol = global_best_seq;
                int pol_E = global_best_E;
                host_steepest_1_2_polish(pol, pol_E, N);
                if (pol_E < global_best_E) {
                    global_best_E = pol_E;
                    global_best_seq = pol;
                }
                push_bucket(global_best_E, global_best_seq);
            }
            if (ce <= e_cutoff) {
                push_bucket(ce, h_out_seq[i]);
            }
        }

        // Trim highest-energy buckets if queue exceeds max_queue
        while (queue_size > max_queue && max_E > min_E) {
            if (!buckets[max_E].empty()) {
                size_t drop = std::min(buckets[max_E].size(), queue_size - max_queue);
                buckets[max_E].resize(buckets[max_E].size() - drop);
                queue_size -= drop;
            }
            if (buckets[max_E].empty()) max_E--;
        }

        step_batches++;
        if (new_best || (step_batches % 250 == 0)) {
            CUDA_CHECK(cudaMemcpy(&unique_states, d_hash_entries, sizeof(uint64_t), cudaMemcpyDeviceToHost));
            CUDA_CHECK(cudaMemcpy(&total_evals, d_total_evals, sizeof(uint64_t), cudaMemcpyDeviceToHost));
            now = std::chrono::steady_clock::now();
            elapsed = std::chrono::duration<double>(now - t0).count();
            double load = (double)unique_states / (double)hash_size;
            if (new_best) {
                double mf = (double)(N * N) / (2.0 * (double)global_best_E);
                printf("[PQ %6.2fs | uniq=%.2fM | q=%zu | minE=%d..%d | %.2f Geval/s] NEW BEST N=%d E=%d MF=%.5f hex=%s\n",
                       elapsed, unique_states / 1e6, queue_size, min_E, max_E,
                       (double)total_evals / std::max(elapsed, 1e-6) / 1e9,
                       N, global_best_E, mf, seq_to_hex_msb(global_best_seq, N).c_str());
                fflush(stdout);
                if (!out_path.empty()) {
                    save_json(out_path, N, global_best_E, global_best_seq, elapsed, total_evals, unique_states);
                }
                if (!records_dir.empty() && global_best_E <= target_E) {
                    std::ostringstream ss;
                    ss << records_dir << "/pq_record_N" << N << "_E" << global_best_E << ".json";
                    save_json(ss.str(), N, global_best_E, global_best_seq, elapsed, total_evals, unique_states);
                }
            } else if (step_batches % 10000 == 0) {
                printf("[PQ %6.2fs | uniq=%.2fM (%.1f%%) | q=%zu | minE=%d..%d | %.2f Geval/s] best E=%d\n",
                       elapsed, unique_states / 1e6, load * 100.0, queue_size, min_E, max_E,
                       (double)total_evals / std::max(elapsed, 1e-6) / 1e9, global_best_E);
                fflush(stdout);
            }
            // Stop cleanly if hash table exceeds 55% load factor
            if (load > 0.55) {
                printf("[PQ %.2fs] Hash load %.1f%% > 55%%; stopping cleanly.\n", elapsed, load * 100.0);
                break;
            }
        }
    }

    CUDA_CHECK(cudaMemcpy(&unique_states, d_hash_entries, sizeof(uint64_t), cudaMemcpyDeviceToHost));
    CUDA_CHECK(cudaMemcpy(&total_evals, d_total_evals, sizeof(uint64_t), cudaMemcpyDeviceToHost));
    auto end_t = std::chrono::steady_clock::now();
    double total_elapsed = std::chrono::duration<double>(end_t - t0).count();
    double mf = (double)(N * N) / (2.0 * (double)global_best_E);
    double gevals_s = (double)total_evals / std::max(total_elapsed, 1e-6) / 1e9;
    printf("DONE PQ_GPU N=%d: best E=%d (MF=%.5f) in %.2fs | %.2fM uniq states | %.3e evals (%.2f Geval/s) | q_rem=%zu\n",
           N, global_best_E, mf, total_elapsed, unique_states / 1e6, (double)total_evals, gevals_s, queue_size);

    if (!out_path.empty()) {
        save_json(out_path, N, global_best_E, global_best_seq, total_elapsed, total_evals, unique_states);
    }

    cudaFree(d_hash);
    cudaFree(d_in_seq);
    cudaFree(d_out_E);
    cudaFree(d_out_seq);
    cudaFree(d_out_count);
    cudaFree(d_hash_entries);
    cudaFree(d_total_evals);
    return 0;
}
