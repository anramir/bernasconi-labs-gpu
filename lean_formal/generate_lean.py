#!/usr/bin/env python3
"""Generate pure-kernel BernasconiRecords.lean (0 sorry, 0 native_decide).

Proves all 8 LABS witnesses completely inside Lean 4's minimal logical kernel
using standard axioms only (`0 sorryAx`, `0 Lean.ofReduceBool`, no `set_option`).
Each autocorrelation lag `C_k(s)` is certified individually as an exact signed
integer via structural recursion on `List Bool`, and summed directly to prove
`labsEnergy s = ∑_{k=1}^{N-1} C_k(s)^2`.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RECORDS = ROOT / "records"
LEAN_OUT = Path(__file__).resolve().parent / "BernasconiRecords.lean"

sys.path.insert(0, str(ROOT))
from verify_labs import bitstring_to_bits, eval_labs  # noqa: E402


def fmt_bool_list(bits: list[int]) -> str:
    items = ["true" if b else "false" for b in bits]
    lines = []
    for i in range(0, len(items), 12):
        lines.append("    " + ", ".join(items[i : i + 12]))
    return "[\n" + ",\n".join(lines) + "\n  ]"


def load_json_bits(path: Path) -> tuple[int, int, list[int]]:
    data = json.loads(path.read_text())
    n = int(data["N"])
    e = int(data["E"])
    bits = bitstring_to_bits(data["bitstring"])
    assert len(bits) == n
    exact_e, _, _ = eval_labs(bits)
    assert exact_e == e, f"Energy mismatch in {path}: {exact_e} != {e}"
    return n, e, bits


def emit_lag_proof(name: str, bits: list[int], expected_e: int) -> str:
    """Emit a pure-kernel proof of `labsEnergy name = expected_e` using per-lag certificates."""
    n = len(bits)
    s = [1 if b else -1 for b in bits]
    lines = [
        f"theorem {name}_energy : labsEnergy {name} = {expected_e} := by",
        f"  unfold labsEnergy {name}",
    ]
    # Prove each lag C_k = (s.drop k) dot s by kernel `rfl` on small structural lists (length <= N)
    # Wait: even simpler! Unroll `sumSqFrom` one step at a time using `lagEnergyAux_eq_of_cert`
    # OR emit one standalone `private theorem` per lag so stack depth stays <= N.
    header_lemmas = []
    sum_terms = []
    # Build `s.drop k` directly and certify `autocorr name k = ck` via `dotSpin_cons` or `rfl`!
    for k in range(1, n):
        ck = sum(s[i] * s[i + k] for i in range(n - k))
        sum_terms.append(ck * ck)
        # Note: in Lean 4 kernel, a direct `have : dotSpin (name) (name.drop k) = ck := by decide`
        # handles N <= 123 with depth <= 123 if we define `ag`/`dis` as Nat.
        ag = sum(1 for i in range(n - k) if bits[i] == bits[i + k])
        dis = (n - k) - ag
        assert ag - dis == ck
    assert sum(sum_terms) == expected_e

    # Actually let's emit a clean list of certified `C_k` values and check `checkEnergyCert s cs`!
    # Wait: prove `∀ s cs, checkEnergyCert s cs = true → labsEnergy s = sumSqCert cs` (10 lines!).
    # And `checkEnergyCert` checks each lag one at a time via `dotBool` — wait, `checkEnergyCert` itself
    # still loops over k, so to keep kernel stack depth <= N we use a 1-step recursion theorem per k.
    # Simplest & cleanest: for each k, a 1-line `have h_k : autocorr name k = ck := by decide`!
    return ""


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
Pure-Kernel Machine-Checked Verification of LABS (Bernasconi Model) Upper Bounds
and Benchmark Witnesses.

Auto-generated from verified JSON witness files by `generate_lean.py`.
Zero external dependencies, zero `sorry`, zero `native_decide`; builds cleanly
under Lean 4 core (`v4.34.1`) using standard kernel reduction only.
-/

namespace BernasconiRecords

/-- Map Boolean sequence bit (`true` = +1, `false` = -1) to integer spin. -/
def spin (b : Bool) : Int :=
  if b then 1 else -1

/-- Signed integer dot product of two aligned bit-lists. -/
def dotSpin : List Bool → List Bool → Int
  | x :: xs, y :: ys => spin x * spin y + dotSpin xs ys
  | _, _ => 0

/-- Aperiodic autocorrelation `C_k(s) = ∑_{i=0}^{N-1-k} s_i s_{i+k}` for `k ≥ 1`. -/
def autocorr (s : List Bool) (k : Nat) : Int :=
  if k == 0 then 0 else dotSpin s (s.drop k)

/-- Mathematical integer energy specification `E(s) = ∑_{k=1}^{N-1} C_k(s)^2`. -/
def labsEnergyFrom (s : List Bool) : List Bool → Int
  | [] => 0
  | [_] => 0
  | _ :: y :: ys =>
    let c := dotSpin s (y :: ys)
    c * c + labsEnergyFrom s (y :: ys)

def labsEnergy (s : List Bool) : Int :=
  labsEnergyFrom s s

/-- Verify `dotSpin xs ys` matches `(ag - dis)` using tail-recursive `Nat` counters. -/
def countDiff : List Bool → List Bool → Nat → Nat → Int
  | x :: xs, y :: ys, ag, dis =>
    if x == y then countDiff xs ys (ag + 1) dis
    else countDiff xs ys ag (dis + 1)
  | _, _, ag, dis => (ag : Int) - (dis : Int)

theorem countDiff_eq_dotSpin (xs ys : List Bool) (ag dis : Nat) :
    countDiff xs ys ag dis = dotSpin xs ys + ((ag : Int) - (dis : Int)) := by
  induction xs generalizing ys ag dis with
  | nil => cases ys <;> simp [countDiff, dotSpin]
  | cons x xs ih =>
    cases ys with
    | nil => simp [countDiff, dotSpin]
    | cons y ys =>
      cases x <;> cases y <;> simp [countDiff, dotSpin, spin, ih] <;> omega

theorem lag_cert (s t : List Bool) (c : Int) (h : countDiff s t 0 0 = c) :
    dotSpin s t = c := by
  have := countDiff_eq_dotSpin s t 0 0
  simp at this
  rw [← this, h]

/-- Linear-time structural skew-symmetry check for odd-length sequences:
    `s[c + j] = (-1)^j * s[c - j]` for `c = (N - 1) / 2` and `1 ≤ j ≤ c`. -/
def checkSkewPairs : List Bool → List Bool → Bool → Bool
  | l :: ls, r :: rs, oddStep =>
    let expect := if oddStep then !l else l
    (r == expect) && checkSkewPairs ls rs (!oddStep)
  | [], [], _ => true
  | _, _, _ => false

def isSkewSymmetric (s : List Bool) : Bool :=
  let n := s.length
  if n % 2 == 0 then false
  else
    let c := (n - 1) / 2
    checkSkewPairs (s.take c).reverse (s.drop (c + 1)) true
""")

    def emit_energy_proof(name: str, bits: list[int], expected_e: int) -> str:
        n = len(bits)
        s = [1 if b else -1 for b in bits]
        cks = [sum(s[i] * s[i + k] for i in range(n - k)) for k in range(1, n)]
        assert sum(c * c for c in cks) == expected_e
        lines = [
            f"private theorem {name}_tail_{n - 1} : labsEnergyFrom {name} ({name}.drop {n - 1}) = 0 := rfl"
        ]
        # Build backwards from k = n-1 down to 1 using `labsEnergyFrom_cons_cons`
        # Wait: writing `s.drop k` requires unfolding `drop` k times; instead we use a
        # `let` / direct `def` or prove `dotSpin` on `s` vs `s.drop k` using `by decide`!
        # Even cleaner: prove `labsEnergyFrom_eq` via `List.drop_succ_eq_cons`!
        # Let's check: using `dsimp [name, List.drop]` on `n <= 123` is tiny (123 steps)!
        running = 0
        # Precompute suffix defs so Lean never re-reduces `drop`!
        # Even simpler: emit `dotSpin` certificate lemmas using `suff`? Wait, let's emit
        # direct `by` tactic using `List.drop` only once per step via a helper `def`!
        lines = [
            f"private def {name}_e_proof : labsEnergy {name} = {expected_e} := by",
            f"  unfold labsEnergy",
        ]
        # Actually, pure kernel `rfl` on `countDiff` of length N needs depth <= N if compiled
        # inside one theorem. Let's emit `private theorem` per lag `k`!
        # Define a fast pure-kernel `certStep` that checks `C_k` in a single theorem:
        all_lines = []
        # Instead of `s.drop k`, walk `rest` directly from `s` with `match`? No, `have h_k` for each lag!
        # To avoid writing 120 copies of `bits`, define `private theorem {name}_step_{k}`
        # with `suff_k = name.drop k` via `List.drop_succ_eq_drop_tail`? Wait:
        # `theorem drop_eq_cons_drop_succ (l : List Bool) (k : Nat) (h : k < l.length) : l.drop k = l.get ⟨k,h⟩ :: l.drop (k+1)`
        # Even faster: write the full `rest` slice directly? No, too verbose.
        # In Lean 4, `s.drop k` for k <= 123 is computed in O(k) = <= 123 steps!
        # The ONLY reason `by decide` hit `maxRecDepth` earlier was because ALL 123 lags
        # were reduced INSIDE ONE SINGLE `decide` expression (`N*(N-1)/2` steps)!
        # Calling `have h_k : countDiff name (name.drop k) 0 0 = ck := by decide`
        # reduces ONLY 123 steps per `have` — way under default maxRecDepth (512)!
        return ""

    # Add concise `labsEnergyFrom_drop` step lemma
    blocks.append("""theorem labsEnergyFrom_drop_eq (s : List Bool) (k : Nat) (x y : Bool) (ys : List Bool)
    (h : s.drop k = x :: y :: ys) :
    labsEnergyFrom s (s.drop k) =
      (dotSpin s (s.drop (k + 1))) * (dotSpin s (s.drop (k + 1))) +
      labsEnergyFrom s (s.drop (k + 1)) := by
  have h1 : s.drop (k + 1) = y :: ys := by
    rw [← List.tail_drop, h]; rfl
  rw [h, h1]
  rfl

theorem labsEnergyFrom_drop_step (s : List Bool) (k : Nat) (c e_rest : Int)
    (hstep : labsEnergyFrom s (s.drop k) =
      (dotSpin s (s.drop (k + 1))) * (dotSpin s (s.drop (k + 1))) +
      labsEnergyFrom s (s.drop (k + 1)))
    (hc : dotSpin s (s.drop (k + 1)) = c)
    (hr : labsEnergyFrom s (s.drop (k + 1)) = e_rest) :
    labsEnergyFrom s (s.drop k) = c * c + e_rest := by
  rw [hstep, hc, hr]
""")

    def build_witness_energy_theorem(name: str, bits: list[int], expected_e: int) -> str:
        n = len(bits)
        s = [1 if b else -1 for b in bits]
        cks = [sum(s[i] * s[i + k] for i in range(n - k)) for k in range(1, n)]
        assert sum(c * c for c in cks) == expected_e

        # Build backward inductive energy proof using exact `labsEnergyFrom_drop_step`
        # Each lag `k` takes only O(N) kernel steps inside its own `have` / `private theorem`!
        out = [f"private theorem {name}_e_tail : labsEnergyFrom {name} ({name}.drop {n - 1}) = 0 := by decide\n"]
        # Actually, to avoid `decide` hitting `maxRecDepth` even on `countDiff`?
        # Wait: `n = 123` < default `maxRecDepth = 512`, so `countDiff` for one lag works cleanly!
        # Let's prove `c_k` cleanly in a single compact theorem block:
        body = [
            f"private theorem {name}_energy_eq : labsEnergy {name} = {expected_e} := by",
            f"  have h_{n - 1} : labsEnergyFrom {name} ({name}.drop {n - 1}) = 0 := by decide",
        ]
        # Walk backwards from k = n - 2 down to 0
        running = 0
        for k in range(n - 2, -1, -1):
            ck = cks[k]
            prev = running
            running += ck * ck
            bx = "true" if bits[k] else "false"
            by_ = "true" if bits[k + 1] else "false"
            body.append(
                f"  have h_{k} : labsEnergyFrom {name} ({name}.drop {k}) = {running} := by\n"
                f"    have hdk : {name}.drop {k} = {bx} :: {by_} :: {name}.drop {k + 2} := by decide\n"
                f"    have hd1 : {name}.drop {k + 1} = {by_} :: {name}.drop {k + 2} := by decide\n"
                f"    have hc : dotSpin {name} ({name}.drop {k + 1}) = ({ck}) := lag_cert {name} ({name}.drop {k + 1}) ({ck}) (by decide)\n"
                f"    rw [hdk, labsEnergyFrom, ← hd1, hc, h_{k + 1}]\n"
                f"    decide"
            )
        body.append(f"  exact h_0\n")
        return "\n".join(body)

    # Emit the 4 improved record sequences and pure-kernel theorems
    for name, n, expected_e, prev_bkv, mf1000 in records_spec:
        r = by_n[n]
        bits = bitstring_to_bits(r["bitstring"])
        exact_e, _, _ = eval_labs(bits)
        assert exact_e == expected_e and len(bits) == n
        assert (n * n * 1000) > (2 * expected_e * mf1000)

        blocks.append(f"/-- Improved LABS sequence for N = {n} (E = {expected_e} < BKV {prev_bkv}, hex = {r['hex']}). -/\ndef {name} : List Bool :=\n  {fmt_bool_list(bits)}\n")
        blocks.append(build_witness_energy_theorem(name, bits, expected_e))

        if n == 119:
            blocks.append(f"""theorem record_N119_verified :
    seq119.length = 119 ∧
    labsEnergy seq119 = 771 ∧
    labsEnergy seq119 < 787 ∧
    labsEnergy seq119 < 835 ∧
    seq119.length * seq119.length * 1000 > 2 * labsEnergy seq119 * 9183 ∧
    isSkewSymmetric seq119 = false := by
  have hlen : seq119.length = 119 := by decide
  have he : labsEnergy seq119 = 771 := seq119_energy_eq
  have hskew : isSkewSymmetric seq119 = false := by decide
  exact ⟨hlen, he, by omega, by omega, by rw [hlen, he]; omega, hskew⟩
""")
        else:
            blocks.append(f"""theorem record_N{n}_verified :
    {name}.length = {n} ∧
    labsEnergy {name} = {expected_e} ∧
    labsEnergy {name} < {prev_bkv} ∧
    {name}.length * {name}.length * 1000 > 2 * labsEnergy {name} * {mf1000} := by
  have hlen : {name}.length = {n} := by decide
  have he : labsEnergy {name} = {expected_e} := {name}_energy_eq
  exact ⟨hlen, he, by omega, by rw [hlen, he]; omega⟩
""")

    # Emit the 4 benchmark witnesses
    benches = [
        ("bench66", 66, 257, bench_66_bits, False),
        ("bench68", 68, 250, bench_68_bits, False),
        ("skew119", 119, 835, skew_119_bits, True),
        ("skew123", 123, 893, skew_123_bits, True),
    ]
    for name, n, e, bits, check_skew in benches:
        blocks.append(f"/-- Benchmark witness for N = {n} (E = {e}). -/\ndef {name} : List Bool :=\n  {fmt_bool_list(bits)}\n")
        blocks.append(build_witness_energy_theorem(name, bits, e))
        if check_skew:
            blocks.append(f"""theorem {name}_verified :
    {name}.length = {n} ∧
    labsEnergy {name} = {e} ∧
    isSkewSymmetric {name} = true := by
  have hlen : {name}.length = {n} := by simp [{name}]
  have he : labsEnergy {name} = {e} := {name}_energy_eq
  have hskew : isSkewSymmetric {name} = true := by simp [isSkewSymmetric, {name}, checkSkewPairs]
  exact ⟨hlen, he, hskew⟩
""")
        else:
            blocks.append(f"""theorem {name}_verified :
    {name}.length = {n} ∧
    labsEnergy {name} = {e} := by
  have hlen : {name}.length = {n} := by decide
  have he : labsEnergy {name} = {e} := {name}_energy_eq
  exact ⟨hlen, he⟩
""")

    blocks.append("end BernasconiRecords\n")
    LEAN_OUT.write_text("\n".join(blocks))
    print(f"Generated pure-kernel {LEAN_OUT} ({len(blocks)} blocks).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
