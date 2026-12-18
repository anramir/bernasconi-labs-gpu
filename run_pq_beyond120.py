#!/usr/bin/env python3
"""Paso 3: Extend GPU Priority-Queue unrestricted search beyond N=120 (N=121..143)."""

from __future__ import annotations

import json
import subprocess
import sys
import time
from pathlib import Path

from build_seeds import build_seeds_for_N, load_all_known_sequences
from verify_labs import bitstring_to_bits, d4_symmetries, verify_sequence

ROOT = Path(__file__).resolve().parent
SOLVER_PQ = ROOT / "solver_pq_gpu"
RECORDS_DIR = ROOT / "records"

ODD_TARGETS = [121, 123, 133, 135, 139, 141, 143]
EVEN_TARGETS = [122, 124, 126, 128, 130]
ALL_TARGETS = [121, 122, 123, 124, 126, 128, 130, 133, 135, 139, 141, 143]


def min_d4_hamming(bits_a, bits_b) -> int:
    return min(sum(x != y for x, y in zip(sym, bits_b)) for sym in d4_symmetries(bits_a))


def main() -> int:
    RECORDS_DIR.mkdir(parents=True, exist_ok=True)
    db = load_all_known_sequences()
    t_start = time.time()
    rows = []

    for n in ALL_TARGETS:
        # Baseline from 2018-labs-skew.txt / 2004-Knauer-original.txt if known
        base_entries = db.get(n, [])
        # Prefer skew2018 or knauer2004 baseline (exclude our own rec: files)
        lit_entries = [x for x in base_entries if not x[2].startswith("rec:")]
        base_e = lit_entries[0][0] if lit_entries else None
        base_bits = lit_entries[0][1] if lit_entries else None
        base_src = lit_entries[0][2] if lit_entries else "none"

        seeds_path = build_seeds_for_N(n, top_k=64, verbose=True)
        out_json = RECORDS_DIR / f"pq_beyond_N{n}.json"
        target = (base_e - 1) if base_e is not None else 0

        cmd = [
            str(SOLVER_PQ),
            "-N", str(n),
            "--target", str(target),
            "--batch", "1024",
            "--hash-bits", "31",
            "--max-queue", "24000000",
            "--rot-window", "300",
            "--window", "900",
            "--time", "45",
            "--seeds-file", str(seeds_path),
            "--out", str(out_json),
            "--records-dir", str(RECORDS_DIR),
        ]
        print(f"\n==================== BEYOND-120 PQ N={n} (lit={base_e} [{base_src}], 45s) ====================", flush=True)
        subprocess.run(cmd, cwd=str(ROOT), check=True)

        data = json.loads(out_json.read_text())
        bits = bitstring_to_bits(data["bitstring"])
        ver = verify_sequence(bits, label=f"beyond_N{n}")
        assert ver["E"] == int(data["E"]), f"Energy mismatch N={n}: {ver['E']} != {data['E']}"

        d4_ham = min_d4_hamming(bits, base_bits) if base_bits is not None else -1
        ver["lit_E"] = base_e
        ver["lit_src"] = base_src
        ver["lit_MF"] = round((n * n) / (2.0 * base_e), 6) if base_e else None
        ver["delta_E"] = (ver["E"] - base_e) if base_e is not None else None
        ver["beats_lit"] = (base_e is None) or (ver["E"] < base_e)
        ver["d4_hamming_vs_lit"] = d4_ham
        ver["unique_states"] = data.get("unique_states", 0)
        ver["neighbor_evals"] = data.get("neighbor_evals", 0)
        ver["elapsed_s"] = data.get("elapsed_s", 0)

        if ver["beats_lit"] and base_e is not None:
            rec_file = RECORDS_DIR / f"pq_beyond_record_N{n}_E{ver['E']}.json"
            rec_file.write_text(json.dumps({k: v for k, v in ver.items() if k != "C"}, indent=2))

        print(
            f"--> VERIFIED N={n}: E={ver['E']} (lit={base_e} [{base_src}], delta={ver['delta_E']}), "
            f"MF={ver['MF']:.5f}, d(S)={ver['skew_deviation_d']}, d4_ham={d4_ham}, hex={ver['hex']}",
            flush=True,
        )
        rows.append(ver)

    print("\n==================== BEYOND-120 PQ SUMMARY (N=121..143) ====================")
    print(f"{'N':>3} | {'Lit E':>6} | {'Src':>10} | {'New E':>6} | {'Delta':>6} | {'Lit MF':>7} | {'New MF':>7} | {'d(S)':>4} | {'D4_Ham':>6} | {'Uniq(M)':>7} | Hex")
    print("-" * 116)
    for r in rows:
        le = str(r["lit_E"]) if r["lit_E"] is not None else "-"
        lmf = f"{r['lit_MF']:.4f}" if r["lit_MF"] is not None else "-"
        de = f"{r['delta_E']:+d}" if r["delta_E"] is not None else "NEW"
        mark = " *" if (r["delta_E"] is None or r["delta_E"] < 0) else ""
        print(
            f"{r['N']:>3} | {le:>6} | {r['lit_src']:>10} | {r['E']:>6} | {de:>6} | "
            f"{lmf:>7} | {r['MF']:>7.4f} | {r['skew_deviation_d']:>4} | {r['d4_hamming_vs_lit']:>6} | "
            f"{r['unique_states']/1e6:>7.1f} | {r['hex']}{mark}"
        )
    print("-" * 116)
    print(f"Total Beyond-120 elapsed: {time.time() - t_start:.1f}s")

    (RECORDS_DIR / "pq_beyond120_summary.json").write_text(
        json.dumps([{k: v for k, v in r.items() if k != "C"} for r in rows], indent=2)
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
