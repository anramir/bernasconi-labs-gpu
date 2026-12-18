#!/usr/bin/env python3
"""Paso 2: Run GPU-Batched Priority-Queue solver (Engine A) on the 16 Table II sizes."""

from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path

from build_seeds import build_seeds_for_N
from verify_labs import (
    ARXIV_2504_00987_WITNESSES,
    BKV_2025,
    bitstring_to_bits,
    d4_symmetries,
    hex_to_bits,
    verify_sequence,
)

ROOT = Path(__file__).resolve().parent
SOLVER_PQ = ROOT / "solver_pq_gpu"
RECORDS_DIR = ROOT / "records"

TABLE_II_SIZES = [92, 98, 99, 104, 106, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120]


def min_d4_hamming(bits_a, bits_b) -> int:
    return min(sum(x != y for x, y in zip(sym, bits_b)) for sym in d4_symmetries(bits_a))


def main() -> int:
    RECORDS_DIR.mkdir(parents=True, exist_ok=True)
    t_start = time.time()
    rows = []

    for n in TABLE_II_SIZES:
        bkv = BKV_2025[n]
        target = bkv - 1
        seeds_path = build_seeds_for_N(n, top_k=64, verbose=True)
        out_json = RECORDS_DIR / f"pq_hunt_N{n}.json"

        cmd = [
            str(SOLVER_PQ),
            "-N", str(n),
            "--target", str(target),
            "--batch", "1024",
            "--hash-bits", "31",
            "--max-queue", "24000000",
            "--rot-window", "300",
            "--window", "900",
            "--time", "60",
            "--seeds-file", str(seeds_path),
            "--out", str(out_json),
            "--records-dir", str(RECORDS_DIR),
        ]
        print(f"\n==================== PQ HUNT N={n} (BKV={bkv}, 60s) ====================", flush=True)
        subprocess.run(cmd, cwd=str(ROOT), check=True)

        data = json.loads(out_json.read_text())
        bits = bitstring_to_bits(data["bitstring"])
        ver = verify_sequence(bits, label=f"pq_N{n}")
        assert ver["E"] == int(data["E"]), f"Energy mismatch N={n}: {ver['E']} != {data['E']}"

        ref_e, ref_hx, _ = ARXIV_2504_00987_WITNESSES[n]
        ref_bits = hex_to_bits(ref_hx, n)
        d4_ham = min_d4_hamming(bits, ref_bits)

        ver["d4_hamming_vs_arxiv"] = d4_ham
        ver["unique_states"] = data.get("unique_states", 0)
        ver["neighbor_evals"] = data.get("neighbor_evals", 0)
        ver["elapsed_s"] = data.get("elapsed_s", 0)
        ver["delta_E"] = ver["E"] - bkv
        ver["old_MF"] = round((n * n) / (2.0 * bkv), 6)

        if ver["is_new_record"]:
            rec_file = RECORDS_DIR / f"pq_record_N{n}_E{ver['E']}.json"
            rec_file.write_text(json.dumps({k: v for k, v in ver.items() if k != "C"}, indent=2))

        print(
            f"--> VERIFIED N={n}: E={ver['E']} (BKV={bkv}, delta={ver['delta_E']:+d}), "
            f"MF={ver['MF']:.5f}, d(S)={ver['skew_deviation_d']}, d4_ham={d4_ham}, "
            f"uniq={ver['unique_states']/1e6:.1f}M, hex={ver['hex']}",
            flush=True,
        )
        rows.append(ver)

    print("\n==================== PQ HUNT SUMMARY (N=92..120) ====================")
    print(f"{'N':>3} | {'BKV':>5} | {'New E':>5} | {'Delta':>6} | {'Old MF':>7} | {'New MF':>7} | {'d(S)':>4} | {'D4_Ham':>6} | {'Uniq(M)':>7} | Hex")
    print("-" * 108)
    new_cnt = 0
    for r in rows:
        if r["is_new_record"]:
            new_cnt += 1
        mark = " *" if r["is_new_record"] else ""
        print(
            f"{r['N']:>3} | {r['BKV_2025']:>5} | {r['E']:>5} | {r['delta_E']:>+6} | "
            f"{r['old_MF']:>7.4f} | {r['MF']:>7.4f} | {r['skew_deviation_d']:>4} | "
            f"{r['d4_hamming_vs_arxiv']:>6} | {r['unique_states']/1e6:>7.1f} | {r['hex']}{mark}"
        )
    print("-" * 108)
    print(f"New world records: {new_cnt}/{len(rows)} | Total elapsed: {time.time() - t_start:.1f}s")

    (RECORDS_DIR / "pq_hunt_summary.json").write_text(
        json.dumps([{k: v for k, v in r.items() if k != "C"} for r in rows], indent=2)
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
