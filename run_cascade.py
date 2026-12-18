#!/usr/bin/env python3
"""Cascade V2 LABS world-record hunt across the 16 open instances in arXiv:2504.00987v2 Table II."""

from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List

from build_seeds import build_seeds_for_N
from verify_labs import BKV_2025, bitstring_to_bits, verify_sequence

ROOT = Path(__file__).resolve().parent
SOLVER_V2 = ROOT / "solver_labs_v2"
RECORDS_DIR = ROOT / "records"

TABLE_II_SIZES = [92, 98, 99, 104, 106, 107, 108, 109, 110, 112, 113, 114, 116, 118, 119, 120]


def run_one(n: int, sec: int, seed: int, pass_tag: str) -> dict:
    bkv = BKV_2025[n]
    target = bkv - 1
    seeds_path = build_seeds_for_N(n, top_k=64, verbose=True)
    out_json = RECORDS_DIR / f"cascade_{pass_tag}_N{n}.json"

    cmd = [
        str(SOLVER_V2),
        "-N", str(n),
        "--target", str(target),
        "--blocks", "1536",
        "--pop", "64",
        "--epoch-gens", "25",
        "--polish-gap", "32",
        "--time", str(sec),
        "--seed", str(seed),
        "--seeds-file", str(seeds_path),
        "--out", str(out_json),
        "--records-dir", str(RECORDS_DIR),
    ]
    print(f"\n=== [{pass_tag}] N={n} (BKV={bkv}, {sec}s, seed={seed}) ===", flush=True)
    subprocess.run(cmd, cwd=str(ROOT), check=True)

    data = json.loads(out_json.read_text())
    bits = bitstring_to_bits(data["bitstring"])
    ver = verify_sequence(bits, label=f"{pass_tag}_N{n}")
    assert ver["E"] == int(data["E"]), f"Energy mismatch N={n}: {ver['E']} != {data['E']}"
    ver["elapsed_s"] = data["elapsed_s"]
    ver["neighbor_evals"] = data["neighbor_evals"]
    ver["seed"] = seed

    if ver["is_new_record"]:
        rec_file = RECORDS_DIR / f"v2_record_N{n}_E{ver['E']}.json"
        rec_file.write_text(json.dumps({k: v for k, v in ver.items() if k != "C"}, indent=2))

    delta = ver["E"] - bkv
    tag = f"NEW RECORD ({delta:+d})!" if ver["is_new_record"] else ("TIED BKV" if delta == 0 else f"{delta:+d}")
    print(
        f"--> VERIFIED [{pass_tag}] N={n}: E={ver['E']} vs BKV={bkv} [{tag}], "
        f"MF={ver['MF']:.5f}, d(S)={ver['skew_deviation_d']}, hex={ver['hex']}",
        flush=True,
    )
    return ver


def main() -> int:
    RECORDS_DIR.mkdir(parents=True, exist_ok=True)
    t_start = time.time()

    best_by_n: Dict[int, dict] = {}
    pass1_new_records: List[int] = []

    print("==================== PASS 1 (16 sizes x 45s) ====================", flush=True)
    for idx, n in enumerate(TABLE_II_SIZES):
        ver = run_one(n, sec=45, seed=300000 + n * 10 + idx, pass_tag="p1")
        best_by_n[n] = ver
        if ver["is_new_record"]:
            pass1_new_records.append(n)

    # Select up to 6 priority lengths for Pass 2 feedback cascade:
    # 1) Neighbors (N±1, N±2) of any newly broken record in Pass 1 (especially if not yet broken or close)
    # 2) Any newly broken records that might descend further, or close/tied sizes
    new_set = set(pass1_new_records)
    scored_p2 = []
    for n in TABLE_II_SIZES:
        cur = best_by_n[n]
        bkv = BKV_2025[n]
        has_new_adj1 = ((n - 1) in new_set) or ((n + 1) in new_set)
        has_new_adj2 = ((n - 2) in new_set) or ((n + 2) in new_set)
        gap = cur["E"] - bkv
        # Priority score: high if adjacent to a new record & not yet deeply beaten, or tied/near BKV
        score = 0.0
        if has_new_adj1:
            score += 100.0
        if has_new_adj2:
            score += 40.0
        if not cur["is_new_record"]:
            score += 30.0 - max(0, gap) * 1.5
        else:
            score += 10.0  # already beaten, can still push deeper if neighbor improved
        scored_p2.append((score, n))

    scored_p2.sort(reverse=True)
    p2_targets = [n for _, n in scored_p2[:6]]
    print(f"\n==================== PASS 2 (6 priority sizes x 60s): {p2_targets} ====================", flush=True)

    for idx, n in enumerate(p2_targets):
        ver = run_one(n, sec=60, seed=400000 + n * 10 + idx, pass_tag="p2")
        if ver["E"] < best_by_n[n]["E"]:
            best_by_n[n] = ver

    # Final exact verification pass over all best sequences
    print("\n==================== FINAL VERIFIED CASCADE TABLE ====================")
    print(f"{'N':>3} | {'BKV_2025':>8} | {'New E':>6} | {'Delta':>6} | {'Old MF':>7} | {'New MF':>7} | {'d(S)':>5} | Hex")
    print("-" * 92)

    final_summary = []
    new_record_count = 0
    for n in TABLE_II_SIZES:
        row = best_by_n[n]
        # Re-verify directly via verify_sequence on bitstring
        re_ver = verify_sequence(bitstring_to_bits(row["bitstring"]), label=f"final_N{n}")
        assert re_ver["E"] == row["E"]
        bkv = BKV_2025[n]
        old_mf = (n * n) / (2.0 * bkv)
        new_mf = re_ver["MF"]
        delta = re_ver["E"] - bkv
        if delta < 0:
            new_record_count += 1
            rec_file = RECORDS_DIR / f"v2_record_N{n}_E{re_ver['E']}.json"
            rec_file.write_text(json.dumps({k: v for k, v in re_ver.items() if k != "C"}, indent=2))
        mark = " *" if delta < 0 else ""
        print(
            f"{n:>3} | {bkv:>8} | {re_ver['E']:>6} | {delta:>+6} | {old_mf:>7.4f} | {new_mf:>7.4f} | {re_ver['skew_deviation_d']:>5} | {re_ver['hex']}{mark}"
        )
        out_row = {k: v for k, v in re_ver.items() if k != "C"}
        out_row["old_MF"] = round(old_mf, 6)
        out_row["delta_E"] = delta
        final_summary.append(out_row)

    elapsed_total = time.time() - t_start
    print("-" * 92)
    print(f"Total new world records strictly beating arXiv:2504.00987v2: {new_record_count}/{len(TABLE_II_SIZES)}")
    print(f"Total Cascade runtime: {elapsed_total:.1f}s")

    (RECORDS_DIR / "cascade_summary.json").write_text(json.dumps(final_summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
