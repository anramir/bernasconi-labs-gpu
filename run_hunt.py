#!/usr/bin/env python3
"""Wave 1 LABS world-record hunt orchestrator and verifier."""

from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path

from verify_labs import BKV_2025, bitstring_to_bits, verify_sequence

ROOT = Path(__file__).resolve().parent
SOLVER = ROOT / "solver_labs_gpu"
RECORDS_DIR = ROOT / "records"

WAVE_1 = [
    (114, 777, 180, 2026114),
    (116, 802, 180, 2026116),
    (110, 707, 180, 2026110),
    (112, 728, 180, 2026112),
    (118, 807, 180, 2026118),
    (92, 490, 180, 2026092),
]


def main() -> int:
    RECORDS_DIR.mkdir(exist_ok=True)
    summary = []
    t_all = time.time()

    for n, bkv, sec, seed in WAVE_1:
        target = bkv - 1
        out_json = RECORDS_DIR / f"hunt_N{n}.json"
        cmd = [
            str(SOLVER),
            "-N", str(n),
            "--target", str(target),
            "--blocks", "1536",
            "--pop", "64",
            "--epoch-gens", "100",
            "--polish-gap", "28",
            "--stagnate", "10",
            "--time", str(sec),
            "--seed", str(seed),
            "--out", str(out_json),
            "--records-dir", str(RECORDS_DIR),
        ]
        print(f"\n==================== HUNT N={n} (BKV={bkv}, target<={target}, {sec}s) ====================", flush=True)
        proc = subprocess.run(cmd, cwd=str(ROOT), check=True)
        _ = proc

        data = json.loads(out_json.read_text())
        bits = bitstring_to_bits(data["bitstring"])
        ver = verify_sequence(bits, label=f"hunt_N{n}")
        assert ver["E"] == int(data["E"]), f"Mismatch for N={n}: {ver['E']} != {data['E']}"
        ver["neighbor_evals"] = data["neighbor_evals"]
        ver["elapsed_s"] = data["elapsed_s"]
        ver["seed"] = seed

        ver_path = RECORDS_DIR / f"verified_N{n}_E{ver['E']}.json"
        ver_path.write_text(json.dumps({k: v for k, v in ver.items() if k != "C"}, indent=2))

        status = "NEW RECORD!" if ver["is_new_record"] else ("TIED BKV" if ver["E"] == bkv else f"+{ver['E'] - bkv} above BKV")
        print(f"--> VERIFIED N={n}: E={ver['E']} (BKV={bkv}, {status}), MF={ver['MF']:.5f}, d(S)={ver['skew_deviation_d']}, hex={ver['hex']}", flush=True)
        summary.append(ver)

    total_time = time.time() - t_all
    print("\n==================== WAVE 1 VERIFIED SUMMARY ====================")
    print(f"{'N':>4} | {'BKV_2025':>8} | {'Our E':>6} | {'Delta':>6} | {'Our MF':>8} | {'d(S)':>5} | {'Geval/s':>7} | Status")
    print("-" * 78)
    for row in summary:
        n = row["N"]
        bkv = row["BKV_2025"]
        delta = row["E"] - bkv
        gevals_s = (row["neighbor_evals"] / max(row["elapsed_s"], 1e-6)) / 1e9
        st = "NEW RECORD" if row["is_new_record"] else ("TIED" if delta == 0 else "OPEN")
        print(f"{n:>4} | {bkv:>8} | {row['E']:>6} | {delta:>+6} | {row['MF']:>8.5f} | {row['skew_deviation_d']:>5} | {gevals_s:>7.2f} | {st}")
    print(f"Total Wave 1 elapsed: {total_time:.1f}s")

    (RECORDS_DIR / "wave1_summary.json").write_text(
        json.dumps([{k: v for k, v in r.items() if k != "C"} for r in summary], indent=2)
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
