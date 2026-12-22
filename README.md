# Improved Ground-State Upper Bounds and Cross-Length Basin Coherence for the Bernasconi (LABS) Spin-Glass Model

Pure-kernel Lean 4 formal verification (`0 sorry`, `0 native_decide`, standard axioms only), cross-length basin coherence analysis, and matrix-free CUDA solvers for the **Bernasconi model / Low Autocorrelation Binary Sequences (LABS)** problem.

**Author:** Andrés Ramírez Martín (`@anramir`), Independent Researcher.

---

## Verified New World Records (Beating `arXiv:2504.00987v2` & BeatArXiv)

All four records strictly improve the Best-Known Values published in Table II of Zhang et al. (`arXiv:2504.00987v2`) and are independently verified both in exact Python integer arithmetic (`verify_labs.py`) and in Lean 4 (`lean_formal/BernasconiRecords.lean`):

| $N$ | Old $E$ | **New $E$** | $\Delta E$ | Old $F_N$ | **New $F_N$** | $d(S)$ | $d_{\text{Ham}}^{D_4}$ | Origin | Witness Hex (MSB-aligned) |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :--- | :--- |
| **108** | 670 | **666** | **$-4$** | 8.7045 | **8.7568** | 15 | 51 | `Del0(109)` | `B4C4A699F7622972947D7C77C3F` |
| **114** | 777 | **761** | **$-16$** | 8.3629 | **8.5388** | 12 | 44 | `Ins2L(112)` | `68125A924FEBB3322BF0F5439CE3C` |
| **118** | 807 | **799** | **$-8$** | 8.6270 | **8.7134** | 15 | 55 | `Del0(119)` | `03E0401BBA57189CCA9C3159534D34` |
| **119** | 787 | **771** | **$-16$** | 8.9968 | **9.1835** | 20$^\dagger$ | 51 | `DelEnd(120)` | `84AD68060864EE7989E1A6C0BA7550` |

*($^\dagger$ For $N=119$, the alternating-sign-transformed representative `D1F83D535D31BB2CDCB4F395EF2004` has the same energy $E=771$ and $d(S)=21$. Across the combined reference archive covering $N \in [4, 449]$, $N=119$ achieves the highest known merit factor for $N \in [104, 124]$, bounded by $N=103$ ($F=9.5577$) and $N=125$ ($F=9.2346$); it is also $64$ units below the provably optimal skew-symmetric energy $835$.)*

---

## Key Components & Benchmarks (`NVIDIA GB10`, 48 SMs)

1. **`solver_labs_gpu.cu` / `solver_labs_v2.cu` — Zero-`tableC` CUDA Memetic Tabu:**
   - Stores only `s_pad` (`int8_t`) + `C[k]` (`int16_t`) in `< 1.5 KB` shared memory per block.
   - Sustains **4.33 Geval/s** (median, `bench_68_s1..5.json`, 768 blocks, $N=68$), **5.14 Geval/s** at $N=92$ (`cascade_p1_N92.json`), and **4.10–4.15 Geval/s** (median **4.14 Geval/s**) across $N \in [98, 120]$.
   - Beats the A100 median TTS on $N=68$ ($E=250$): **4.30 s** median across 5 seeds (`5/5`, range `1.42–16.74 s`) vs **5.15 s** on A100.
2. **`solver_mts_clean.cu` — Controlled $D_4$-Alignment Ablation ($N=68$):**
   - `--d4-align 0`: `5/5` solved, median **19.21 s** (median **4.98 Geval/s**).
   - `--d4-align 1`: `3/5` solved `< 30 s`, median **28.57 s** (median **4.94 Geval/s**).
3. **`solver_pq_gpu.cu` — Unified-Memory Priority-Queue Flooding (16 GB On-GPU Hash Table):**
   - Uses `2^31` lock-free 64-bit slots (**16.00 GB**) in unified memory + $O(1)$ host bucket queue + 12 rotation/indel moves.
   - Explored **8.89 billion unique 4-fold states** (`438.61M–586.68M` per length in 60 s across `N=92..120`, peak **0.84 Geval/s** at $N=119$).
4. **`solver_sokol_skew.cu` — Even-Lag Skew-Symmetric Parallel SAW (`L <= 255`):**
   - Solves $L=119$ ($E=835$) in **1.37 s** (**2.69 Geval/s**) and $L=123$ ($E=893$) in **20.51 s** (**2.70 Geval/s**) from random initialization.
   - On $L \in \{231, 237, 241, 243, 245, 247\}$ (`90–120 s` runs at **1.59–1.60 Geval/s**), stalls at $E=3758\text{–}4379$ ($F=6.95\text{–}7.47$), quantifying the unconstrained skew-SAW scaling wall.

---

## Quick Reproduction

```bash
# 1. Exact Python verification of published baselines and all records
python3 verify_labs.py --selftest
python3 verify_labs.py --json records/v2_record_N108_E666.json
python3 verify_labs.py --json records/v2_record_N114_E761.json
python3 verify_labs.py --json records/v2_record_N118_E799.json
python3 verify_labs.py --json records/v2_record_N119_E771.json

# 2. Build and self-test CUDA solvers
nvcc -O3 -arch=native -o solver_labs_gpu solver_labs_gpu.cu && ./solver_labs_gpu --selftest
nvcc -O3 -arch=native -o solver_labs_v2 solver_labs_v2.cu && ./solver_labs_v2 --selftest
nvcc -O3 -arch=native -o solver_mts_clean solver_mts_clean.cu && ./solver_mts_clean --selftest
nvcc -O3 -arch=native -o solver_pq_gpu solver_pq_gpu.cu && ./solver_pq_gpu --selftest
nvcc -O3 -arch=native -o solver_sokol_skew solver_sokol_skew.cu && ./solver_sokol_skew --selftest

# 3. Machine-checked Lean 4 verification (v4.34.1, 0 errors, 0 warnings)
cd lean_formal && lake build --wfail

# 4. Regenerate vector PDF & PNG publication figures and compile PDF
python3 make_figures.py
tectonic -X compile --keep-logs paper.tex
```

Note on Lean 4 verification: all eight theorems in `lean_formal/BernasconiRecords.lean` are proved inside the pure Lean 4 logical kernel (`v4.34.1`, zero external dependencies) using structural `List Bool` definitions, a proven equivalence to the signed integer autocorrelation sum (`countDiff_eq_dotSpin`, `lag_cert`), and per-lag kernel `decide` certificates — with **zero `sorry`, zero `native_decide`, zero `Classical.choice`**, depending solely on `[propext, Quot.sound]`. Every witness is cross-checked independently in arbitrary-precision Python integer arithmetic (`verify_labs.py`).

---

## AI Assistance Disclosure

AI-assisted tooling (Antigravity) was used to support literature organization, search orchestration, drafting of CUDA, Python, and Lean 4 code, verification tooling, and prose editing. All research direction, experimental design, mathematical checks, artifact reviews, and final scientific claims were directed, verified, and approved by **Andrés Ramírez Martín**, who assumes full responsibility for this work and its released artifacts.

---

## License

- **Source code** (`*.cu`, `*.py`, build/verification scripts): [Apache License 2.0](LICENSE).
- **Manuscript, figures, and sequence witnesses** (`paper.tex`, `paper.pdf`, `figures/`, `records/`): [CC BY 4.0](LICENSE-DATA-CC-BY-4.0.txt).

---

## Acknowledgments & Citation

We gratefully acknowledge the baseline sequence witnesses published by Zhang et al. (`arXiv:2504.00987v2`), the [`borkob/git_labs`](https://github.com/borkob/git_labs) archive, and [`beatarxiv/beatarxiv`](https://github.com/beatarxiv/beatarxiv) deterministic verifiers.

```bibtex
@misc{ramirezmartin2026labs_gb10,
  author       = {Ram{\'i}rez Mart{\'i}n, Andr{\'e}s},
  title        = {Improved Ground-State Upper Bounds and Cross-Length Basin Coherence for the Bernasconi (LABS) Spin-Glass Model},
  year         = {2026},
  howpublished = {\url{https://github.com/anramir/bernasconi-labs-gpu}}
}
```
