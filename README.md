# Bernasconi (LABS) Spin-Glass GPU Solvers & Lean 4 Verified World Records

GPU-accelerated search, landscape analysis, and Lean 4 formal verification for the **Bernasconi model / Low Autocorrelation Binary Sequences (LABS)** problem on NVIDIA Grace Blackwell (`GB10`, `sm_121a`, 128 GB LPDDR5X unified memory).

---

## Verified New World Records (Beating `arXiv:2504.00987v2` & BeatArXiv)

All four records strictly improve the Best-Known Values published in Table II of Zhang et al. (`arXiv:2504.00987v2`) and are independently verified both in exact Python integer arithmetic (`verify_labs.py`) and in Lean 4 (`lean_formal/BernasconiRecords.lean`):

| $N$ | Old $E$ | **New $E$** | $\Delta E$ | Old $F_N$ | **New $F_N$** | $d(S)$ | $d_{\text{Ham}}^{D_4}$ | Witness Hex (MSB-aligned) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :--- |
| **108** | 670 | **666** | **$-4$** | 8.7045 | **8.7568** | 15 | 51 | `B4C4A699F7622972947D7C77C3F` |
| **114** | 777 | **761** | **$-16$** | 8.3629 | **8.5388** | 12 | 44 | `68125A924FEBB3322BF0F5439CE3C` |
| **118** | 807 | **799** | **$-8$** | 8.6270 | **8.7134** | 15 | 55 | `03E0401BBA57189CCA9C3159534D34` |
| **119** | 787 | **771** | **$-16$** | 8.9968 | **9.1835** | 20 | 51 | `84AD68060864EE7989E1A6C0BA7550` |

*(For $N=119$, $E=771$ is also $64$ units below the provably optimal skew-symmetric energy $835$.)*

---

## Key Components & Benchmarks (`NVIDIA GB10`, 48 SMs)

1. **`solver_labs_gpu.cu` / `solver_labs_v2.cu` — Zero-`tableC` CUDA Memetic Tabu:**
   - Stores only `s_pad` (`int8_t`) + `C[k]` (`int16_t`) in `< 1.5 KB` shared memory per block.
   - Reaches **4.72 – 5.14 Geval/s** sustained neighbor evaluations.
   - Beats JPMorgan A100 median TTS on $N=68$ ($E=250$): **4.30 s** median across 5 seeds (`5/5`) vs **5.15 s** on A100.
2. **`solver_mts_clean.cu` — Controlled $D_4$-Alignment Ablation ($N=68$):**
   - `--d4-align 0`: `5/5` solved, median **19.21 s** (`4.98 Geval/s`).
   - `--d4-align 1`: `3/5` solved `< 30s`, median **28.57 s** (`4.90 Geval/s`).
3. **`solver_pq_gpu.cu` — Unified-Memory Priority-Queue Flooding (16 GB On-GPU Hash Table):**
   - Uses `2^31` lock-free 64-bit slots (**16.00 GB**) in unified memory + $O(1)$ host bucket queue + 12 rotation/indel moves.
   - Flooded **8.89 billion unique 4-fold states** (`438.6M–586.7M` per length in 60 s across `N=92..120`).
4. **`solver_sokol_skew.cu` — Even-Lag Skew-Symmetric Parallel SAW (`L <= 255`):**
   - Solves $L=119$ ($E=835$) in **1.36 s** and $L=123$ ($E=893$) in **20.51 s** from random initialization (**2.70 Geval/s**).

---

## Quick Reproduction

```bash
# 1. Exact Python verification of published baselines and all records
python3 verify_labs.py --selftest
python3 verify_labs.py --json records/v2_record_N119_E771.json

# 2. Build and self-test CUDA solvers
nvcc -O3 -arch=native -o solver_labs_gpu solver_labs_gpu.cu && ./solver_labs_gpu --selftest
nvcc -O3 -arch=native -o solver_labs_v2 solver_labs_v2.cu && ./solver_labs_v2 --selftest
nvcc -O3 -arch=native -o solver_mts_clean solver_mts_clean.cu && ./solver_mts_clean --selftest
nvcc -O3 -arch=native -o solver_pq_gpu solver_pq_gpu.cu && ./solver_pq_gpu --selftest
nvcc -O3 -arch=native -o solver_sokol_skew solver_sokol_skew.cu && ./solver_sokol_skew --selftest

# 3. Machine-checked Lean 4 verification (v4.34.1, 0 errors, 0 warnings)
cd lean_formal && lake build --wfail

# 4. Regenerate publication figures and compile PDF natively with LaTeX
python3 make_figures.py
tectonic paper.tex   # or pdflatex paper.tex
```

---

## License

- **Source code** (`*.cu`, `*.py`, build/verification scripts): [Apache License 2.0](LICENSE).
- **Manuscript, figures, and sequence witnesses** (`paper.tex`, `paper.pdf`, `figures/`, `records/`): [CC BY 4.0](LICENSE-DATA-CC-BY-4.0.txt).

---

## Acknowledgments & Citation

**Author:** Andrés Ramírez (`@anramir`), Independent Researcher.  
**Toolchain:** Antigravity + custom CUDA/Lean 4 on NVIDIA GB10 (`sm_121a`, 128 GB unified memory).

We gratefully acknowledge the baseline sequence witnesses published by Zhang et al. (`arXiv:2504.00987v2`), the [`borkob/git_labs`](https://github.com/borkob/git_labs) archive, and [`beatarxiv/beatarxiv`](https://github.com/beatarxiv/beatarxiv) deterministic verifiers.

```bibtex
@misc{ramirez2026labs_gb10,
  author       = {Ram{\'i}rez, Andr{\'e}s},
  title        = {Four Formally Verified World Records and Cross-Length Basin Coherence in the Bernasconi (LABS) Spin-Glass Model on Unified-Memory Grace Blackwell GPUs},
  year         = {2026},
  howpublished = {\url{https://github.com/anramir/bernasconi-labs-gpu}}
}
```
