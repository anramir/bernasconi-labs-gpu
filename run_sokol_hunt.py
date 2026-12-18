#!/usr/bin/env python3
"""Paso 2.4: Pure GPU Parallel SAW hunt (no seeds) on low-P(opt) targets from arXiv:2210.15962 Table 7."""

from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path

from verify_labs import bitstring_to_bits, verify_sequence

ROOT = Path(__file__).resolve().parent
SOLVER_SK = ROOT / "solver_sokol_skew"
RECORDS_DIR = ROOT / "records"

# Target odd lengths from arXiv:2210.15962 Table 7 (E_best, MF_best, P_opt)
TARGETS_SOKOL = [
    (231, 2963, 9.0046, "78%", 90),
    (237, 3118, 9.0072, "46%", 120),
    (241, 3216, 9.0300, "29%", 120),
    (243, 3233, 9.1322, "23%", 120),
    (245, 3226, 9.3033, "17%", 120),
    (247, 3259, 9.3601, "13%", 120),
]


def main() -> int:
    RECORDS_DIR.mkdir(parents=True, exist_ok=True)
    t_start = time.time()
    rows = []

    for idx, (L, old_e, old_mf, p_opt, sec) in enumerate(TARGETS_SOKOL):
        out_json = RECORDS_DIR / f"sokol_hunt_L{L}.json"
        seed = 500000 + L * 10 + idx
        target = old_e - 1
        cmd = [
            str(SOLVER_SK),
            "-L", str(L),
            "--target", str(target),
            "--blocks", "1536",
            "--pop", "64",
            "--walks", "8",
            "--time", str(sec),
            "--seed", str(seed),
            "--out", str(out_json),
            "--records-dir", str(RECORDS_DIR),
        ]
        print(f"\n==================== SOKOL_SKEW L={L} (Table7 E={old_e}, MF={old_mf}, P={p_opt}, {sec}s) ====================", flush=True)
        subprocess.run(cmd, cwd=str(ROOT), check=True)

        data = json.loads(out_json.read_text())
        bits = bitstring_to_bits(data["bitstring"])
        ver = verify_sequence(bits, label=f"sokol_L{L}")
        assert ver["E"] == int(data["E"]), f"Energy mismatch L={L}: {ver['E']} != {data['E']}"
        assert ver["skew_deviation_d"] == 0, f"Expected skew_deviation==0 for L={L}, got {ver['skew_deviation_d']}"

        delta = ver["E"] - old_e
        beats = delta < 0
        if beats:
            rec_file = RECORDS_DIR / f"sokol_record_L{L}_E{ver['E']}.json"
            rec_file.write_text(json.dumps({k: v for k, v in ver.items() if k != "C"}, indent=2))

        ver["old_E"] = old_e
        ver["old_MF"] = old_mf
        ver["P_opt"] = p_opt
        ver["delta_E"] = delta
        ver["beats_table7"] = beats
        ver["elapsed_s"] = data.get("elapsed_s", 0)
        ver["neighbor_evals"] = data.get("neighbor_evals", 0)

        print(
            f"--> VERIFIED L={L}: E={ver['E']} vs Table7={old_e} (delta={delta:+d}), "
            f"MF={ver['MF']:.5f}, d(S)={ver['skew_deviation_d']}, hex={ver['hex']}",
            flush=True,
        )
        rows.append(ver)

    print("\n==================== SOKOL_SKEW VERIFIED SUMMARY (L=231..247) ====================")
    print(f"{'L':>3} | {'Old E':>6} | {'Our E':>6} | {'Delta':>6} | {'Old MF':>7} | {'Our MF':>7} | {'P_opt':>5} | {'d(S)':>4} | {'Geval/s':>7}")
    print("-" * 82)
    for r in rows:
        gevals_s = r["neighbor_evals"] / max(r["elapsed_s"], 1e-6) / 1e9
        mark = " *" if r["beats_table7"] else ""
        print(
            f"{r['N']:>3} | {r['old_E']:>6} | {r['E']:>6} | {r['delta_E']:>+6} | "
            f"{r['old_MF']:>7.4f} | {r['MF']:>7.4f} | {r['P_opt']:>5} | {r['skew_deviation_d']:>4} | {gevals_s:>7.2f}{mark}"
        )
    print("-" * 82)
    print(f"Total Sokol-Skew hunt elapsed: {time.time() - t_start:.1f}s")

    (RECORDS_DIR / "sokol_hunt_summary.json").write_text(
        json.dumps([{k: v for k, v in r.items() if k != "C"} for r in rows], indent=2)
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
