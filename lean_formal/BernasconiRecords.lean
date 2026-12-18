/-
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

/-- Verified record sequence for N = 108 (E = 666 < BKV 670, hex = B4C4A699F7622972947D7C77C3F). -/
def seq108 : Array Bool :=
  #[
    true, false, true, true, false, true, false, false, true, true, false, false,
    false, true, false, false, true, false, true, false, false, true, true, false,
    true, false, false, true, true, false, false, true, true, true, true, true,
    false, true, true, true, false, true, true, false, false, false, true, false,
    false, false, true, false, true, false, false, true, false, true, true, true,
    false, false, true, false, true, false, false, true, false, true, false, false,
    false, true, true, true, true, true, false, true, false, true, true, true,
    true, true, false, false, false, true, true, true, false, true, true, true,
    true, true, false, false, false, false, true, true, true, true, true, true
  ]

theorem record_N108_verified :
    seq108.size = 108 ∧
    labsEnergy seq108 = 666 ∧
    labsEnergy seq108 < 670 ∧
    (seq108.size * seq108.size * 1000 : Int) > 2 * labsEnergy seq108 * 8756 := by
  native_decide

/-- Verified record sequence for N = 114 (E = 761 < BKV 777, hex = 68125A924FEBB3322BF0F5439CE3C). -/
def seq114 : Array Bool :=
  #[
    false, true, true, false, true, false, false, false, false, false, false, true,
    false, false, true, false, false, true, false, true, true, false, true, false,
    true, false, false, true, false, false, true, false, false, true, false, false,
    true, true, true, true, true, true, true, false, true, false, true, true,
    true, false, true, true, false, false, true, true, false, false, true, true,
    false, false, true, false, false, false, true, false, true, false, true, true,
    true, true, true, true, false, false, false, false, true, true, true, true,
    false, true, false, true, false, true, false, false, false, false, true, true,
    true, false, false, true, true, true, false, false, true, true, true, false,
    false, false, true, true, true, true
  ]

theorem record_N114_verified :
    seq114.size = 114 ∧
    labsEnergy seq114 = 761 ∧
    labsEnergy seq114 < 777 ∧
    (seq114.size * seq114.size * 1000 : Int) > 2 * labsEnergy seq114 * 8538 := by
  native_decide

/-- Verified record sequence for N = 118 (E = 799 < BKV 807, hex = 03E0401BBA57189CCA9C3159534D34). -/
def seq118 : Array Bool :=
  #[
    false, false, false, false, false, false, true, true, true, true, true, false,
    false, false, false, false, false, true, false, false, false, false, false, false,
    false, false, false, true, true, false, true, true, true, false, true, true,
    true, false, true, false, false, true, false, true, false, true, true, true,
    false, false, false, true, true, false, false, false, true, false, false, true,
    true, true, false, false, true, true, false, false, true, false, true, false,
    true, false, false, true, true, true, false, false, false, false, true, true,
    false, false, false, true, false, true, false, true, true, false, false, true,
    false, true, false, true, false, false, true, true, false, true, false, false,
    true, true, false, true, false, false, true, true, false, true
  ]

theorem record_N118_verified :
    seq118.size = 118 ∧
    labsEnergy seq118 = 799 ∧
    labsEnergy seq118 < 807 ∧
    (seq118.size * seq118.size * 1000 : Int) > 2 * labsEnergy seq118 * 8713 := by
  native_decide

/-- Verified record sequence for N = 119 (E = 771 < BKV 787, hex = 84AD68060864EE7989E1A6C0BA7550). -/
def seq119 : Array Bool :=
  #[
    true, false, false, false, false, true, false, false, true, false, true, false,
    true, true, false, true, false, true, true, false, true, false, false, false,
    false, false, false, false, false, true, true, false, false, false, false, false,
    true, false, false, false, false, true, true, false, false, true, false, false,
    true, true, true, false, true, true, true, false, false, true, true, true,
    true, false, false, true, true, false, false, false, true, false, false, true,
    true, true, true, false, false, false, false, true, true, false, true, false,
    false, true, true, false, true, true, false, false, false, false, false, false,
    true, false, true, true, true, false, true, false, false, true, true, true,
    false, true, false, true, false, true, false, true, false, false, false
  ]

theorem record_N119_verified :
    seq119.size = 119 ∧
    labsEnergy seq119 = 771 ∧
    labsEnergy seq119 < 787 ∧
    (seq119.size * seq119.size * 1000 : Int) > 2 * labsEnergy seq119 * 9183 ∧
    labsEnergy seq119 < 835 ∧
    isSkewSymmetric seq119 = false := by
  native_decide

/-- Benchmark witness for N = 66 (E = 257). -/
def bench66 : Array Bool :=
  #[
    true, true, false, true, false, false, true, false, true, false, false, true,
    false, true, true, false, false, true, true, false, false, false, false, false,
    false, false, false, false, false, false, true, true, false, false, true, true,
    false, true, false, true, false, true, false, true, false, true, true, false,
    false, true, true, false, false, false, false, true, true, true, true, true,
    false, false, false, false, true, true
  ]

theorem bench66_verified :
    bench66.size = 66 ∧
    labsEnergy bench66 = 257 := by
  native_decide

/-- Benchmark witness for N = 68 (E = 250). -/
def bench68 : Array Bool :=
  #[
    false, true, false, true, false, true, false, true, false, true, true, true,
    true, false, true, false, false, false, false, true, true, true, true, true,
    true, true, false, false, true, true, true, false, false, true, false, false,
    true, true, true, false, false, true, true, true, true, true, false, true,
    true, true, true, false, true, true, false, true, false, false, true, true,
    false, false, true, false, false, true, false, false
  ]

theorem bench68_verified :
    bench68.size = 68 ∧
    labsEnergy bench68 = 250 := by
  native_decide

/-- Benchmark witness for N = 119 (E = 835). -/
def skew119 : Array Bool :=
  #[
    false, true, false, false, false, true, true, true, false, true, false, true,
    false, false, false, true, false, true, true, true, false, false, false, true,
    true, false, false, false, true, true, false, true, true, false, true, false,
    false, false, false, false, true, true, true, true, true, true, false, true,
    true, true, false, true, false, false, false, false, false, true, false, false,
    true, true, true, false, true, false, true, true, true, true, false, true,
    true, true, false, true, false, true, false, false, true, false, true, false,
    false, false, false, true, true, true, false, false, true, false, false, true,
    true, false, true, true, false, true, true, true, true, false, true, true,
    true, true, true, true, false, true, true, false, true, true, true
  ]

theorem skew119_verified :
    skew119.size = 119 ∧
    labsEnergy skew119 = 835 ∧
    isSkewSymmetric skew119 = true := by
  native_decide

/-- Benchmark witness for N = 123 (E = 893). -/
def skew123 : Array Bool :=
  #[
    false, false, true, true, false, true, true, false, false, true, false, true,
    true, true, false, true, false, false, false, true, false, true, true, false,
    false, false, false, false, true, true, true, false, false, false, true, false,
    true, true, false, false, false, true, false, false, false, false, false, false,
    true, true, false, true, false, true, false, true, true, false, true, false,
    true, false, false, false, false, false, false, true, true, true, true, true,
    true, true, false, false, true, false, true, false, true, true, true, false,
    true, true, false, false, false, false, true, false, false, true, false, false,
    true, false, true, false, false, true, true, true, true, false, true, true,
    true, true, false, true, true, true, true, false, false, true, true, true,
    false, false, true
  ]

theorem skew123_verified :
    skew123.size = 123 ∧
    labsEnergy skew123 = 893 ∧
    isSkewSymmetric skew123 = true := by
  native_decide

end BernasconiRecords
