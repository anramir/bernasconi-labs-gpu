#!/usr/bin/env python3
"""Generate BernasconiRecords.lean directly from verified JSON witnesses."""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RECORDS = ROOT / "records"
LEAN_OUT = Path(__file__).resolve().parent / "BernasconiRecords.lean"

sys.path.insert(0, str(ROOT))
from verify_labs import bitstring_to_bits, eval_labs  # noqa: E402


def fmt_bool_array(bits: list[int]) -> str:
    items = ["true" if b else "false" for b in bits]
    lines = []
    for i in range(0, len(items), 12):
        lines.append("    " + ", ".join(items[i : i + 12]))
    return "#[\n" + ",\n".join(lines) + "\n  ]"


def load_json_bits(path: Path) -> tuple[int, int, list[int]]:
    data = json.loads(path.read_text())
    n = int(data["N"])
    e = int(data["E"])
    bits = bitstring_to_bits(data["bitstring"])
    assert len(bits) == n
    exact_e, _, _ = eval_labs(bits)
    assert exact_e == e, f"Energy mismatch in {path}: {exact_e} != {e}"
    return n, e, bits


def main() -> int:
    cascade = json.loads((RECORDS / "cascade_summary.json").read_text())
    by_n = {int(r["N"]): r for r in cascade}

    records_spec = [
        ("seq108", 108, 666, 670, 8756),   # MF = 8.75676 > 8.756
        ("seq114", 114, 761, 777, 8538),   # MF = 8.53876 > 8.538
        ("seq118", 118, 799, 807, 8713),   # MF = 8.71339 > 8.713
        ("seq119", 119, 771, 787, 9183),   # MF = 9.18353 > 9.183
    ]

    bench_66_n, bench_66_e, bench_66_bits = load_json_bits(ROOT / "bench_66_s2.json")
    bench_68_n, bench_68_e, bench_68_bits = load_json_bits(ROOT / "bench_68_s1.json")
    skew_119_n, skew_119_e, skew_119_bits = load_json_bits(RECORDS / "bench_skew_119.json")
    skew_123_n, skew_123_e, skew_123_bits = load_json_bits(RECORDS / "bench_skew_123.json")

    assert bench_66_n == 66 and bench_66_e == 257
    assert bench_68_n == 68 and bench_68_e == 250
    assert skew_119_n == 119 and skew_119_e == 835
    assert skew_123_n == 123 and skew_123_e == 893

    blocks = []
    blocks.append("""/-
Formal Machine-Checked Verification of New LABS (Bernasconi Model) World Records
and GPU Benchmark Witnesses.

Auto-generated from verified JSON witness files by `generate_lean.py`.
Zero external dependencies; builds cleanly under Lean 4 core (`v4.34.1`).
-/

namespace BernasconiRecords

/-- Map Boolean sequence bit (`true` = +1, `false` = -1) to integer spin. -/
def spin (b : Bool) : Int :=
  if b then 1 else -1

/-- Aperiodic autocorrelation `C_k(s) = ∑_{i=0}^{N-1-k} s_i s_{i+k}` for `k ≥ 1`. -/
def autocorr (s : Array Bool) (k : Nat) : Int :=
  let n := s.size
  if k == 0 || k >= n then 0
  else
    let count := n - k
    Nat.fold count (fun i _ acc => acc + spin (s[i]!) * spin (s[i + k]!)) 0

/-- Bernasconi / LABS aperiodic energy `E(s) = ∑_{k=1}^{N-1} C_k(s)^2`. -/
def labsEnergy (s : Array Bool) : Int :=
  let n := s.size
  if n < 2 then 0
  else
    Nat.fold (n - 1) (fun idx _ acc =>
      let k := idx + 1
      let ck := autocorr s k
      acc + ck * ck) 0

/-- Exact skew-symmetry predicate for odd-length binary sequences:
    `s[c + j] = (-1)^j * s[c - j]` for `c = (N - 1) / 2` and `1 ≤ j ≤ c`. -/
def isSkewSymmetric (s : Array Bool) : Bool :=
  let n := s.size
  if n % 2 == 0 || n == 0 then false
  else
    let c := (n - 1) / 2
    Nat.fold c (fun idx _ ok =>
      let j := idx + 1
      let lhs := spin (s[c + j]!)
      let sign : Int := if j % 2 == 1 then -1 else 1
      let rhs := sign * spin (s[c - j]!)
      ok && (lhs == rhs)) true
""")

    tactic = sys.argv[1] if len(sys.argv) > 1 else "native_decide"

    # Emit the 4 world-record sequences and theorems
    for name, n, expected_e, prev_bkv, mf1000 in records_spec:
        r = by_n[n]
        bits = bitstring_to_bits(r["bitstring"])
        exact_e, _, _ = eval_labs(bits)
        assert exact_e == expected_e and len(bits) == n
        assert (n * n * 1000) > (2 * expected_e * mf1000)

        blocks.append(f"/-- Verified record sequence for N = {n} (E = {expected_e} < BKV {prev_bkv}, hex = {r['hex']}). -/\ndef {name} : Array Bool :=\n  {fmt_bool_array(bits)}\n")

        extra_conj = ""
        if n == 119:
            extra_conj = " ∧\n    labsEnergy seq119 < 835 ∧\n    isSkewSymmetric seq119 = false"

        blocks.append(f"""theorem record_N{n}_verified :
    {name}.size = {n} ∧
    labsEnergy {name} = {expected_e} ∧
    labsEnergy {name} < {prev_bkv} ∧
    ({name}.size * {name}.size * 1000 : Int) > 2 * labsEnergy {name} * {mf1000}{extra_conj} := by
  {tactic}
""")

    # Emit the 4 benchmark witnesses
    benches = [
        ("bench66", 66, 257, bench_66_bits, False),
        ("bench68", 68, 250, bench_68_bits, False),
        ("skew119", 119, 835, skew_119_bits, True),
        ("skew123", 123, 893, skew_123_bits, True),
    ]
    for name, n, e, bits, check_skew in benches:
        blocks.append(f"/-- Benchmark witness for N = {n} (E = {e}). -/\ndef {name} : Array Bool :=\n  {fmt_bool_array(bits)}\n")
        skew_part = f" ∧\n    isSkewSymmetric {name} = true" if check_skew else ""
        blocks.append(f"""theorem {name}_verified :
    {name}.size = {n} ∧
    labsEnergy {name} = {e}{skew_part} := by
  {tactic}
""")

    blocks.append("end BernasconiRecords\n")
    LEAN_OUT.write_text("\n".join(blocks))
    print(f"Generated {LEAN_OUT} using tactic `{tactic}`.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
