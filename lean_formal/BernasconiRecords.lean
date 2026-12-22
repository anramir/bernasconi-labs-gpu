/-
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

theorem labsEnergyFrom_drop_eq (s : List Bool) (k : Nat) (x y : Bool) (ys : List Bool)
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

/-- Improved LABS sequence for N = 108 (E = 666 < BKV 670, hex = B4C4A699F7622972947D7C77C3F). -/
def seq108 : List Bool :=
  [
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

private theorem seq108_energy_eq : labsEnergy seq108 = 666 := by
  have h_107 : labsEnergyFrom seq108 (seq108.drop 107) = 0 := by decide
  have h_106 : labsEnergyFrom seq108 (seq108.drop 106) = 1 := by
    have hdk : seq108.drop 106 = true :: true :: seq108.drop 108 := by decide
    have hd1 : seq108.drop 107 = true :: seq108.drop 108 := by decide
    have hc : dotSpin seq108 (seq108.drop 107) = (1) := lag_cert seq108 (seq108.drop 107) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_107]
    decide
  have h_105 : labsEnergyFrom seq108 (seq108.drop 105) = 1 := by
    have hdk : seq108.drop 105 = true :: true :: seq108.drop 107 := by decide
    have hd1 : seq108.drop 106 = true :: seq108.drop 107 := by decide
    have hc : dotSpin seq108 (seq108.drop 106) = (0) := lag_cert seq108 (seq108.drop 106) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_106]
    decide
  have h_104 : labsEnergyFrom seq108 (seq108.drop 104) = 2 := by
    have hdk : seq108.drop 104 = true :: true :: seq108.drop 106 := by decide
    have hd1 : seq108.drop 105 = true :: seq108.drop 106 := by decide
    have hc : dotSpin seq108 (seq108.drop 105) = (1) := lag_cert seq108 (seq108.drop 105) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_105]
    decide
  have h_103 : labsEnergyFrom seq108 (seq108.drop 103) = 6 := by
    have hdk : seq108.drop 103 = true :: true :: seq108.drop 105 := by decide
    have hd1 : seq108.drop 104 = true :: seq108.drop 105 := by decide
    have hc : dotSpin seq108 (seq108.drop 104) = (2) := lag_cert seq108 (seq108.drop 104) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_104]
    decide
  have h_102 : labsEnergyFrom seq108 (seq108.drop 102) = 7 := by
    have hdk : seq108.drop 102 = true :: true :: seq108.drop 104 := by decide
    have hd1 : seq108.drop 103 = true :: seq108.drop 104 := by decide
    have hc : dotSpin seq108 (seq108.drop 103) = (1) := lag_cert seq108 (seq108.drop 103) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_103]
    decide
  have h_101 : labsEnergyFrom seq108 (seq108.drop 101) = 11 := by
    have hdk : seq108.drop 101 = false :: true :: seq108.drop 103 := by decide
    have hd1 : seq108.drop 102 = true :: seq108.drop 103 := by decide
    have hc : dotSpin seq108 (seq108.drop 102) = (2) := lag_cert seq108 (seq108.drop 102) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_102]
    decide
  have h_100 : labsEnergyFrom seq108 (seq108.drop 100) = 12 := by
    have hdk : seq108.drop 100 = false :: false :: seq108.drop 102 := by decide
    have hd1 : seq108.drop 101 = false :: seq108.drop 102 := by decide
    have hc : dotSpin seq108 (seq108.drop 101) = (-1) := lag_cert seq108 (seq108.drop 101) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_101]
    decide
  have h_99 : labsEnergyFrom seq108 (seq108.drop 99) = 12 := by
    have hdk : seq108.drop 99 = false :: false :: seq108.drop 101 := by decide
    have hd1 : seq108.drop 100 = false :: seq108.drop 101 := by decide
    have hc : dotSpin seq108 (seq108.drop 100) = (0) := lag_cert seq108 (seq108.drop 100) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_100]
    decide
  have h_98 : labsEnergyFrom seq108 (seq108.drop 98) = 13 := by
    have hdk : seq108.drop 98 = false :: false :: seq108.drop 100 := by decide
    have hd1 : seq108.drop 99 = false :: seq108.drop 100 := by decide
    have hc : dotSpin seq108 (seq108.drop 99) = (-1) := lag_cert seq108 (seq108.drop 99) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_99]
    decide
  have h_97 : labsEnergyFrom seq108 (seq108.drop 97) = 17 := by
    have hdk : seq108.drop 97 = true :: false :: seq108.drop 99 := by decide
    have hd1 : seq108.drop 98 = false :: seq108.drop 99 := by decide
    have hc : dotSpin seq108 (seq108.drop 98) = (-2) := lag_cert seq108 (seq108.drop 98) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_98]
    decide
  have h_96 : labsEnergyFrom seq108 (seq108.drop 96) = 18 := by
    have hdk : seq108.drop 96 = true :: true :: seq108.drop 98 := by decide
    have hd1 : seq108.drop 97 = true :: seq108.drop 98 := by decide
    have hc : dotSpin seq108 (seq108.drop 97) = (1) := lag_cert seq108 (seq108.drop 97) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_97]
    decide
  have h_95 : labsEnergyFrom seq108 (seq108.drop 95) = 34 := by
    have hdk : seq108.drop 95 = true :: true :: seq108.drop 97 := by decide
    have hd1 : seq108.drop 96 = true :: seq108.drop 97 := by decide
    have hc : dotSpin seq108 (seq108.drop 96) = (-4) := lag_cert seq108 (seq108.drop 96) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_96]
    decide
  have h_94 : labsEnergyFrom seq108 (seq108.drop 94) = 35 := by
    have hdk : seq108.drop 94 = true :: true :: seq108.drop 96 := by decide
    have hd1 : seq108.drop 95 = true :: seq108.drop 96 := by decide
    have hc : dotSpin seq108 (seq108.drop 95) = (-1) := lag_cert seq108 (seq108.drop 95) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_95]
    decide
  have h_93 : labsEnergyFrom seq108 (seq108.drop 93) = 51 := by
    have hdk : seq108.drop 93 = true :: true :: seq108.drop 95 := by decide
    have hd1 : seq108.drop 94 = true :: seq108.drop 95 := by decide
    have hc : dotSpin seq108 (seq108.drop 94) = (4) := lag_cert seq108 (seq108.drop 94) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_94]
    decide
  have h_92 : labsEnergyFrom seq108 (seq108.drop 92) = 52 := by
    have hdk : seq108.drop 92 = false :: true :: seq108.drop 94 := by decide
    have hd1 : seq108.drop 93 = true :: seq108.drop 94 := by decide
    have hc : dotSpin seq108 (seq108.drop 93) = (-1) := lag_cert seq108 (seq108.drop 93) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_93]
    decide
  have h_91 : labsEnergyFrom seq108 (seq108.drop 91) = 68 := by
    have hdk : seq108.drop 91 = true :: false :: seq108.drop 93 := by decide
    have hd1 : seq108.drop 92 = false :: seq108.drop 93 := by decide
    have hc : dotSpin seq108 (seq108.drop 92) = (-4) := lag_cert seq108 (seq108.drop 92) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_92]
    decide
  have h_90 : labsEnergyFrom seq108 (seq108.drop 90) = 69 := by
    have hdk : seq108.drop 90 = true :: true :: seq108.drop 92 := by decide
    have hd1 : seq108.drop 91 = true :: seq108.drop 92 := by decide
    have hc : dotSpin seq108 (seq108.drop 91) = (1) := lag_cert seq108 (seq108.drop 91) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_91]
    decide
  have h_89 : labsEnergyFrom seq108 (seq108.drop 89) = 85 := by
    have hdk : seq108.drop 89 = true :: true :: seq108.drop 91 := by decide
    have hd1 : seq108.drop 90 = true :: seq108.drop 91 := by decide
    have hc : dotSpin seq108 (seq108.drop 90) = (-4) := lag_cert seq108 (seq108.drop 90) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_90]
    decide
  have h_88 : labsEnergyFrom seq108 (seq108.drop 88) = 86 := by
    have hdk : seq108.drop 88 = false :: true :: seq108.drop 90 := by decide
    have hd1 : seq108.drop 89 = true :: seq108.drop 90 := by decide
    have hc : dotSpin seq108 (seq108.drop 89) = (1) := lag_cert seq108 (seq108.drop 89) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_89]
    decide
  have h_87 : labsEnergyFrom seq108 (seq108.drop 87) = 90 := by
    have hdk : seq108.drop 87 = false :: false :: seq108.drop 89 := by decide
    have hd1 : seq108.drop 88 = false :: seq108.drop 89 := by decide
    have hc : dotSpin seq108 (seq108.drop 88) = (2) := lag_cert seq108 (seq108.drop 88) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_88]
    decide
  have h_86 : labsEnergyFrom seq108 (seq108.drop 86) = 91 := by
    have hdk : seq108.drop 86 = false :: false :: seq108.drop 88 := by decide
    have hd1 : seq108.drop 87 = false :: seq108.drop 88 := by decide
    have hc : dotSpin seq108 (seq108.drop 87) = (-1) := lag_cert seq108 (seq108.drop 87) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_87]
    decide
  have h_85 : labsEnergyFrom seq108 (seq108.drop 85) = 95 := by
    have hdk : seq108.drop 85 = true :: false :: seq108.drop 87 := by decide
    have hd1 : seq108.drop 86 = false :: seq108.drop 87 := by decide
    have hc : dotSpin seq108 (seq108.drop 86) = (2) := lag_cert seq108 (seq108.drop 86) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_86]
    decide
  have h_84 : labsEnergyFrom seq108 (seq108.drop 84) = 96 := by
    have hdk : seq108.drop 84 = true :: true :: seq108.drop 86 := by decide
    have hd1 : seq108.drop 85 = true :: seq108.drop 86 := by decide
    have hc : dotSpin seq108 (seq108.drop 85) = (-1) := lag_cert seq108 (seq108.drop 85) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_85]
    decide
  have h_83 : labsEnergyFrom seq108 (seq108.drop 83) = 100 := by
    have hdk : seq108.drop 83 = true :: true :: seq108.drop 85 := by decide
    have hd1 : seq108.drop 84 = true :: seq108.drop 85 := by decide
    have hc : dotSpin seq108 (seq108.drop 84) = (-2) := lag_cert seq108 (seq108.drop 84) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_84]
    decide
  have h_82 : labsEnergyFrom seq108 (seq108.drop 82) = 125 := by
    have hdk : seq108.drop 82 = true :: true :: seq108.drop 84 := by decide
    have hd1 : seq108.drop 83 = true :: seq108.drop 84 := by decide
    have hc : dotSpin seq108 (seq108.drop 83) = (-5) := lag_cert seq108 (seq108.drop 83) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_83]
    decide
  have h_81 : labsEnergyFrom seq108 (seq108.drop 81) = 129 := by
    have hdk : seq108.drop 81 = true :: true :: seq108.drop 83 := by decide
    have hd1 : seq108.drop 82 = true :: seq108.drop 83 := by decide
    have hc : dotSpin seq108 (seq108.drop 82) = (2) := lag_cert seq108 (seq108.drop 82) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_82]
    decide
  have h_80 : labsEnergyFrom seq108 (seq108.drop 80) = 154 := by
    have hdk : seq108.drop 80 = false :: true :: seq108.drop 82 := by decide
    have hd1 : seq108.drop 81 = true :: seq108.drop 82 := by decide
    have hc : dotSpin seq108 (seq108.drop 81) = (5) := lag_cert seq108 (seq108.drop 81) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_81]
    decide
  have h_79 : labsEnergyFrom seq108 (seq108.drop 79) = 154 := by
    have hdk : seq108.drop 79 = true :: false :: seq108.drop 81 := by decide
    have hd1 : seq108.drop 80 = false :: seq108.drop 81 := by decide
    have hc : dotSpin seq108 (seq108.drop 80) = (0) := lag_cert seq108 (seq108.drop 80) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_80]
    decide
  have h_78 : labsEnergyFrom seq108 (seq108.drop 78) = 163 := by
    have hdk : seq108.drop 78 = false :: true :: seq108.drop 80 := by decide
    have hd1 : seq108.drop 79 = true :: seq108.drop 80 := by decide
    have hc : dotSpin seq108 (seq108.drop 79) = (-3) := lag_cert seq108 (seq108.drop 79) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_79]
    decide
  have h_77 : labsEnergyFrom seq108 (seq108.drop 77) = 199 := by
    have hdk : seq108.drop 77 = true :: false :: seq108.drop 79 := by decide
    have hd1 : seq108.drop 78 = false :: seq108.drop 79 := by decide
    have hc : dotSpin seq108 (seq108.drop 78) = (-6) := lag_cert seq108 (seq108.drop 78) (-6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_78]
    decide
  have h_76 : labsEnergyFrom seq108 (seq108.drop 76) = 208 := by
    have hdk : seq108.drop 76 = true :: true :: seq108.drop 78 := by decide
    have hd1 : seq108.drop 77 = true :: seq108.drop 78 := by decide
    have hc : dotSpin seq108 (seq108.drop 77) = (-3) := lag_cert seq108 (seq108.drop 77) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_77]
    decide
  have h_75 : labsEnergyFrom seq108 (seq108.drop 75) = 212 := by
    have hdk : seq108.drop 75 = true :: true :: seq108.drop 77 := by decide
    have hd1 : seq108.drop 76 = true :: seq108.drop 77 := by decide
    have hc : dotSpin seq108 (seq108.drop 76) = (2) := lag_cert seq108 (seq108.drop 76) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_76]
    decide
  have h_74 : labsEnergyFrom seq108 (seq108.drop 74) = 221 := by
    have hdk : seq108.drop 74 = true :: true :: seq108.drop 76 := by decide
    have hd1 : seq108.drop 75 = true :: seq108.drop 76 := by decide
    have hc : dotSpin seq108 (seq108.drop 75) = (3) := lag_cert seq108 (seq108.drop 75) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_75]
    decide
  have h_73 : labsEnergyFrom seq108 (seq108.drop 73) = 237 := by
    have hdk : seq108.drop 73 = true :: true :: seq108.drop 75 := by decide
    have hd1 : seq108.drop 74 = true :: seq108.drop 75 := by decide
    have hc : dotSpin seq108 (seq108.drop 74) = (4) := lag_cert seq108 (seq108.drop 74) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_74]
    decide
  have h_72 : labsEnergyFrom seq108 (seq108.drop 72) = 262 := by
    have hdk : seq108.drop 72 = false :: true :: seq108.drop 74 := by decide
    have hd1 : seq108.drop 73 = true :: seq108.drop 74 := by decide
    have hc : dotSpin seq108 (seq108.drop 73) = (5) := lag_cert seq108 (seq108.drop 73) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_73]
    decide
  have h_71 : labsEnergyFrom seq108 (seq108.drop 71) = 278 := by
    have hdk : seq108.drop 71 = false :: false :: seq108.drop 73 := by decide
    have hd1 : seq108.drop 72 = false :: seq108.drop 73 := by decide
    have hc : dotSpin seq108 (seq108.drop 72) = (4) := lag_cert seq108 (seq108.drop 72) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_72]
    decide
  have h_70 : labsEnergyFrom seq108 (seq108.drop 70) = 279 := by
    have hdk : seq108.drop 70 = false :: false :: seq108.drop 72 := by decide
    have hd1 : seq108.drop 71 = false :: seq108.drop 72 := by decide
    have hc : dotSpin seq108 (seq108.drop 71) = (1) := lag_cert seq108 (seq108.drop 71) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_71]
    decide
  have h_69 : labsEnergyFrom seq108 (seq108.drop 69) = 295 := by
    have hdk : seq108.drop 69 = true :: false :: seq108.drop 71 := by decide
    have hd1 : seq108.drop 70 = false :: seq108.drop 71 := by decide
    have hc : dotSpin seq108 (seq108.drop 70) = (-4) := lag_cert seq108 (seq108.drop 70) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_70]
    decide
  have h_68 : labsEnergyFrom seq108 (seq108.drop 68) = 320 := by
    have hdk : seq108.drop 68 = false :: true :: seq108.drop 70 := by decide
    have hd1 : seq108.drop 69 = true :: seq108.drop 70 := by decide
    have hc : dotSpin seq108 (seq108.drop 69) = (5) := lag_cert seq108 (seq108.drop 69) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_69]
    decide
  have h_67 : labsEnergyFrom seq108 (seq108.drop 67) = 320 := by
    have hdk : seq108.drop 67 = true :: false :: seq108.drop 69 := by decide
    have hd1 : seq108.drop 68 = false :: seq108.drop 69 := by decide
    have hc : dotSpin seq108 (seq108.drop 68) = (0) := lag_cert seq108 (seq108.drop 68) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_68]
    decide
  have h_66 : labsEnergyFrom seq108 (seq108.drop 66) = 321 := by
    have hdk : seq108.drop 66 = false :: true :: seq108.drop 68 := by decide
    have hd1 : seq108.drop 67 = true :: seq108.drop 68 := by decide
    have hc : dotSpin seq108 (seq108.drop 67) = (-1) := lag_cert seq108 (seq108.drop 67) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_67]
    decide
  have h_65 : labsEnergyFrom seq108 (seq108.drop 65) = 325 := by
    have hdk : seq108.drop 65 = false :: false :: seq108.drop 67 := by decide
    have hd1 : seq108.drop 66 = false :: seq108.drop 67 := by decide
    have hc : dotSpin seq108 (seq108.drop 66) = (-2) := lag_cert seq108 (seq108.drop 66) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_66]
    decide
  have h_64 : labsEnergyFrom seq108 (seq108.drop 64) = 334 := by
    have hdk : seq108.drop 64 = true :: false :: seq108.drop 66 := by decide
    have hd1 : seq108.drop 65 = false :: seq108.drop 66 := by decide
    have hc : dotSpin seq108 (seq108.drop 65) = (-3) := lag_cert seq108 (seq108.drop 65) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_65]
    decide
  have h_63 : labsEnergyFrom seq108 (seq108.drop 63) = 334 := by
    have hdk : seq108.drop 63 = false :: true :: seq108.drop 65 := by decide
    have hd1 : seq108.drop 64 = true :: seq108.drop 65 := by decide
    have hc : dotSpin seq108 (seq108.drop 64) = (0) := lag_cert seq108 (seq108.drop 64) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_64]
    decide
  have h_62 : labsEnergyFrom seq108 (seq108.drop 62) = 343 := by
    have hdk : seq108.drop 62 = true :: false :: seq108.drop 64 := by decide
    have hd1 : seq108.drop 63 = false :: seq108.drop 64 := by decide
    have hc : dotSpin seq108 (seq108.drop 63) = (-3) := lag_cert seq108 (seq108.drop 63) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_63]
    decide
  have h_61 : labsEnergyFrom seq108 (seq108.drop 61) = 343 := by
    have hdk : seq108.drop 61 = false :: true :: seq108.drop 63 := by decide
    have hd1 : seq108.drop 62 = true :: seq108.drop 63 := by decide
    have hc : dotSpin seq108 (seq108.drop 62) = (0) := lag_cert seq108 (seq108.drop 62) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_62]
    decide
  have h_60 : labsEnergyFrom seq108 (seq108.drop 60) = 352 := by
    have hdk : seq108.drop 60 = false :: false :: seq108.drop 62 := by decide
    have hd1 : seq108.drop 61 = false :: seq108.drop 62 := by decide
    have hc : dotSpin seq108 (seq108.drop 61) = (3) := lag_cert seq108 (seq108.drop 61) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_61]
    decide
  have h_59 : labsEnergyFrom seq108 (seq108.drop 59) = 368 := by
    have hdk : seq108.drop 59 = true :: false :: seq108.drop 61 := by decide
    have hd1 : seq108.drop 60 = false :: seq108.drop 61 := by decide
    have hc : dotSpin seq108 (seq108.drop 60) = (-4) := lag_cert seq108 (seq108.drop 60) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_60]
    decide
  have h_58 : labsEnergyFrom seq108 (seq108.drop 58) = 369 := by
    have hdk : seq108.drop 58 = true :: true :: seq108.drop 60 := by decide
    have hd1 : seq108.drop 59 = true :: seq108.drop 60 := by decide
    have hc : dotSpin seq108 (seq108.drop 59) = (-1) := lag_cert seq108 (seq108.drop 59) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_59]
    decide
  have h_57 : labsEnergyFrom seq108 (seq108.drop 57) = 373 := by
    have hdk : seq108.drop 57 = true :: true :: seq108.drop 59 := by decide
    have hd1 : seq108.drop 58 = true :: seq108.drop 59 := by decide
    have hc : dotSpin seq108 (seq108.drop 58) = (-2) := lag_cert seq108 (seq108.drop 58) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_58]
    decide
  have h_56 : labsEnergyFrom seq108 (seq108.drop 56) = 382 := by
    have hdk : seq108.drop 56 = false :: true :: seq108.drop 58 := by decide
    have hd1 : seq108.drop 57 = true :: seq108.drop 58 := by decide
    have hc : dotSpin seq108 (seq108.drop 57) = (3) := lag_cert seq108 (seq108.drop 57) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_57]
    decide
  have h_55 : labsEnergyFrom seq108 (seq108.drop 55) = 398 := by
    have hdk : seq108.drop 55 = true :: false :: seq108.drop 57 := by decide
    have hd1 : seq108.drop 56 = false :: seq108.drop 57 := by decide
    have hc : dotSpin seq108 (seq108.drop 56) = (4) := lag_cert seq108 (seq108.drop 56) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_56]
    decide
  have h_54 : labsEnergyFrom seq108 (seq108.drop 54) = 423 := by
    have hdk : seq108.drop 54 = false :: true :: seq108.drop 56 := by decide
    have hd1 : seq108.drop 55 = true :: seq108.drop 56 := by decide
    have hc : dotSpin seq108 (seq108.drop 55) = (5) := lag_cert seq108 (seq108.drop 55) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_55]
    decide
  have h_53 : labsEnergyFrom seq108 (seq108.drop 53) = 427 := by
    have hdk : seq108.drop 53 = false :: false :: seq108.drop 55 := by decide
    have hd1 : seq108.drop 54 = false :: seq108.drop 55 := by decide
    have hc : dotSpin seq108 (seq108.drop 54) = (-2) := lag_cert seq108 (seq108.drop 54) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_54]
    decide
  have h_52 : labsEnergyFrom seq108 (seq108.drop 52) = 428 := by
    have hdk : seq108.drop 52 = true :: false :: seq108.drop 54 := by decide
    have hd1 : seq108.drop 53 = false :: seq108.drop 54 := by decide
    have hc : dotSpin seq108 (seq108.drop 53) = (-1) := lag_cert seq108 (seq108.drop 53) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_53]
    decide
  have h_51 : labsEnergyFrom seq108 (seq108.drop 51) = 444 := by
    have hdk : seq108.drop 51 = false :: true :: seq108.drop 53 := by decide
    have hd1 : seq108.drop 52 = true :: seq108.drop 53 := by decide
    have hc : dotSpin seq108 (seq108.drop 52) = (4) := lag_cert seq108 (seq108.drop 52) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_52]
    decide
  have h_50 : labsEnergyFrom seq108 (seq108.drop 50) = 445 := by
    have hdk : seq108.drop 50 = true :: false :: seq108.drop 52 := by decide
    have hd1 : seq108.drop 51 = false :: seq108.drop 52 := by decide
    have hc : dotSpin seq108 (seq108.drop 51) = (1) := lag_cert seq108 (seq108.drop 51) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_51]
    decide
  have h_49 : labsEnergyFrom seq108 (seq108.drop 49) = 449 := by
    have hdk : seq108.drop 49 = false :: true :: seq108.drop 51 := by decide
    have hd1 : seq108.drop 50 = true :: seq108.drop 51 := by decide
    have hc : dotSpin seq108 (seq108.drop 50) = (2) := lag_cert seq108 (seq108.drop 50) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_50]
    decide
  have h_48 : labsEnergyFrom seq108 (seq108.drop 48) = 450 := by
    have hdk : seq108.drop 48 = false :: false :: seq108.drop 50 := by decide
    have hd1 : seq108.drop 49 = false :: seq108.drop 50 := by decide
    have hc : dotSpin seq108 (seq108.drop 49) = (1) := lag_cert seq108 (seq108.drop 49) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_49]
    decide
  have h_47 : labsEnergyFrom seq108 (seq108.drop 47) = 450 := by
    have hdk : seq108.drop 47 = false :: false :: seq108.drop 49 := by decide
    have hd1 : seq108.drop 48 = false :: seq108.drop 49 := by decide
    have hc : dotSpin seq108 (seq108.drop 48) = (0) := lag_cert seq108 (seq108.drop 48) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_48]
    decide
  have h_46 : labsEnergyFrom seq108 (seq108.drop 46) = 451 := by
    have hdk : seq108.drop 46 = true :: false :: seq108.drop 48 := by decide
    have hd1 : seq108.drop 47 = false :: seq108.drop 48 := by decide
    have hc : dotSpin seq108 (seq108.drop 47) = (1) := lag_cert seq108 (seq108.drop 47) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_47]
    decide
  have h_45 : labsEnergyFrom seq108 (seq108.drop 45) = 451 := by
    have hdk : seq108.drop 45 = false :: true :: seq108.drop 47 := by decide
    have hd1 : seq108.drop 46 = true :: seq108.drop 47 := by decide
    have hc : dotSpin seq108 (seq108.drop 46) = (0) := lag_cert seq108 (seq108.drop 46) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_46]
    decide
  have h_44 : labsEnergyFrom seq108 (seq108.drop 44) = 452 := by
    have hdk : seq108.drop 44 = false :: false :: seq108.drop 46 := by decide
    have hd1 : seq108.drop 45 = false :: seq108.drop 46 := by decide
    have hc : dotSpin seq108 (seq108.drop 45) = (-1) := lag_cert seq108 (seq108.drop 45) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_45]
    decide
  have h_43 : labsEnergyFrom seq108 (seq108.drop 43) = 452 := by
    have hdk : seq108.drop 43 = false :: false :: seq108.drop 45 := by decide
    have hd1 : seq108.drop 44 = false :: seq108.drop 45 := by decide
    have hc : dotSpin seq108 (seq108.drop 44) = (0) := lag_cert seq108 (seq108.drop 44) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_44]
    decide
  have h_42 : labsEnergyFrom seq108 (seq108.drop 42) = 461 := by
    have hdk : seq108.drop 42 = true :: false :: seq108.drop 44 := by decide
    have hd1 : seq108.drop 43 = false :: seq108.drop 44 := by decide
    have hc : dotSpin seq108 (seq108.drop 43) = (3) := lag_cert seq108 (seq108.drop 43) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_43]
    decide
  have h_41 : labsEnergyFrom seq108 (seq108.drop 41) = 465 := by
    have hdk : seq108.drop 41 = true :: true :: seq108.drop 43 := by decide
    have hd1 : seq108.drop 42 = true :: seq108.drop 43 := by decide
    have hc : dotSpin seq108 (seq108.drop 42) = (2) := lag_cert seq108 (seq108.drop 42) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_42]
    decide
  have h_40 : labsEnergyFrom seq108 (seq108.drop 40) = 466 := by
    have hdk : seq108.drop 40 = false :: true :: seq108.drop 42 := by decide
    have hd1 : seq108.drop 41 = true :: seq108.drop 42 := by decide
    have hc : dotSpin seq108 (seq108.drop 41) = (1) := lag_cert seq108 (seq108.drop 41) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_41]
    decide
  have h_39 : labsEnergyFrom seq108 (seq108.drop 39) = 482 := by
    have hdk : seq108.drop 39 = true :: false :: seq108.drop 41 := by decide
    have hd1 : seq108.drop 40 = false :: seq108.drop 41 := by decide
    have hc : dotSpin seq108 (seq108.drop 40) = (-4) := lag_cert seq108 (seq108.drop 40) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_40]
    decide
  have h_38 : labsEnergyFrom seq108 (seq108.drop 38) = 491 := by
    have hdk : seq108.drop 38 = true :: true :: seq108.drop 40 := by decide
    have hd1 : seq108.drop 39 = true :: seq108.drop 40 := by decide
    have hc : dotSpin seq108 (seq108.drop 39) = (3) := lag_cert seq108 (seq108.drop 39) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_39]
    decide
  have h_37 : labsEnergyFrom seq108 (seq108.drop 37) = 491 := by
    have hdk : seq108.drop 37 = true :: true :: seq108.drop 39 := by decide
    have hd1 : seq108.drop 38 = true :: seq108.drop 39 := by decide
    have hc : dotSpin seq108 (seq108.drop 38) = (0) := lag_cert seq108 (seq108.drop 38) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_38]
    decide
  have h_36 : labsEnergyFrom seq108 (seq108.drop 36) = 500 := by
    have hdk : seq108.drop 36 = false :: true :: seq108.drop 38 := by decide
    have hd1 : seq108.drop 37 = true :: seq108.drop 38 := by decide
    have hc : dotSpin seq108 (seq108.drop 37) = (3) := lag_cert seq108 (seq108.drop 37) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_37]
    decide
  have h_35 : labsEnergyFrom seq108 (seq108.drop 35) = 500 := by
    have hdk : seq108.drop 35 = true :: false :: seq108.drop 37 := by decide
    have hd1 : seq108.drop 36 = false :: seq108.drop 37 := by decide
    have hc : dotSpin seq108 (seq108.drop 36) = (0) := lag_cert seq108 (seq108.drop 36) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_36]
    decide
  have h_34 : labsEnergyFrom seq108 (seq108.drop 34) = 501 := by
    have hdk : seq108.drop 34 = true :: true :: seq108.drop 36 := by decide
    have hd1 : seq108.drop 35 = true :: seq108.drop 36 := by decide
    have hc : dotSpin seq108 (seq108.drop 35) = (-1) := lag_cert seq108 (seq108.drop 35) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_35]
    decide
  have h_33 : labsEnergyFrom seq108 (seq108.drop 33) = 501 := by
    have hdk : seq108.drop 33 = true :: true :: seq108.drop 35 := by decide
    have hd1 : seq108.drop 34 = true :: seq108.drop 35 := by decide
    have hc : dotSpin seq108 (seq108.drop 34) = (0) := lag_cert seq108 (seq108.drop 34) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_34]
    decide
  have h_32 : labsEnergyFrom seq108 (seq108.drop 32) = 502 := by
    have hdk : seq108.drop 32 = true :: true :: seq108.drop 34 := by decide
    have hd1 : seq108.drop 33 = true :: seq108.drop 34 := by decide
    have hc : dotSpin seq108 (seq108.drop 33) = (1) := lag_cert seq108 (seq108.drop 33) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_33]
    decide
  have h_31 : labsEnergyFrom seq108 (seq108.drop 31) = 506 := by
    have hdk : seq108.drop 31 = true :: true :: seq108.drop 33 := by decide
    have hd1 : seq108.drop 32 = true :: seq108.drop 33 := by decide
    have hc : dotSpin seq108 (seq108.drop 32) = (-2) := lag_cert seq108 (seq108.drop 32) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_32]
    decide
  have h_30 : labsEnergyFrom seq108 (seq108.drop 30) = 507 := by
    have hdk : seq108.drop 30 = false :: true :: seq108.drop 32 := by decide
    have hd1 : seq108.drop 31 = true :: seq108.drop 32 := by decide
    have hc : dotSpin seq108 (seq108.drop 31) = (-1) := lag_cert seq108 (seq108.drop 31) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_31]
    decide
  have h_29 : labsEnergyFrom seq108 (seq108.drop 29) = 511 := by
    have hdk : seq108.drop 29 = false :: false :: seq108.drop 31 := by decide
    have hd1 : seq108.drop 30 = false :: seq108.drop 31 := by decide
    have hc : dotSpin seq108 (seq108.drop 30) = (2) := lag_cert seq108 (seq108.drop 30) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_30]
    decide
  have h_28 : labsEnergyFrom seq108 (seq108.drop 28) = 512 := by
    have hdk : seq108.drop 28 = true :: false :: seq108.drop 30 := by decide
    have hd1 : seq108.drop 29 = false :: seq108.drop 30 := by decide
    have hc : dotSpin seq108 (seq108.drop 29) = (-1) := lag_cert seq108 (seq108.drop 29) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_29]
    decide
  have h_27 : labsEnergyFrom seq108 (seq108.drop 27) = 512 := by
    have hdk : seq108.drop 27 = true :: true :: seq108.drop 29 := by decide
    have hd1 : seq108.drop 28 = true :: seq108.drop 29 := by decide
    have hc : dotSpin seq108 (seq108.drop 28) = (0) := lag_cert seq108 (seq108.drop 28) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_28]
    decide
  have h_26 : labsEnergyFrom seq108 (seq108.drop 26) = 537 := by
    have hdk : seq108.drop 26 = false :: true :: seq108.drop 28 := by decide
    have hd1 : seq108.drop 27 = true :: seq108.drop 28 := by decide
    have hc : dotSpin seq108 (seq108.drop 27) = (-5) := lag_cert seq108 (seq108.drop 27) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_27]
    decide
  have h_25 : labsEnergyFrom seq108 (seq108.drop 25) = 541 := by
    have hdk : seq108.drop 25 = false :: false :: seq108.drop 27 := by decide
    have hd1 : seq108.drop 26 = false :: seq108.drop 27 := by decide
    have hc : dotSpin seq108 (seq108.drop 26) = (-2) := lag_cert seq108 (seq108.drop 26) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_26]
    decide
  have h_24 : labsEnergyFrom seq108 (seq108.drop 24) = 542 := by
    have hdk : seq108.drop 24 = true :: false :: seq108.drop 26 := by decide
    have hd1 : seq108.drop 25 = false :: seq108.drop 26 := by decide
    have hc : dotSpin seq108 (seq108.drop 25) = (1) := lag_cert seq108 (seq108.drop 25) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_25]
    decide
  have h_23 : labsEnergyFrom seq108 (seq108.drop 23) = 546 := by
    have hdk : seq108.drop 23 = false :: true :: seq108.drop 25 := by decide
    have hd1 : seq108.drop 24 = true :: seq108.drop 25 := by decide
    have hc : dotSpin seq108 (seq108.drop 24) = (2) := lag_cert seq108 (seq108.drop 24) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_24]
    decide
  have h_22 : labsEnergyFrom seq108 (seq108.drop 22) = 555 := by
    have hdk : seq108.drop 22 = true :: false :: seq108.drop 24 := by decide
    have hd1 : seq108.drop 23 = false :: seq108.drop 24 := by decide
    have hc : dotSpin seq108 (seq108.drop 23) = (-3) := lag_cert seq108 (seq108.drop 23) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_23]
    decide
  have h_21 : labsEnergyFrom seq108 (seq108.drop 21) = 559 := by
    have hdk : seq108.drop 21 = true :: true :: seq108.drop 23 := by decide
    have hd1 : seq108.drop 22 = true :: seq108.drop 23 := by decide
    have hc : dotSpin seq108 (seq108.drop 22) = (2) := lag_cert seq108 (seq108.drop 22) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_22]
    decide
  have h_20 : labsEnergyFrom seq108 (seq108.drop 20) = 560 := by
    have hdk : seq108.drop 20 = false :: true :: seq108.drop 22 := by decide
    have hd1 : seq108.drop 21 = true :: seq108.drop 22 := by decide
    have hc : dotSpin seq108 (seq108.drop 21) = (1) := lag_cert seq108 (seq108.drop 21) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_21]
    decide
  have h_19 : labsEnergyFrom seq108 (seq108.drop 19) = 564 := by
    have hdk : seq108.drop 19 = false :: false :: seq108.drop 21 := by decide
    have hd1 : seq108.drop 20 = false :: seq108.drop 21 := by decide
    have hc : dotSpin seq108 (seq108.drop 20) = (2) := lag_cert seq108 (seq108.drop 20) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_20]
    decide
  have h_18 : labsEnergyFrom seq108 (seq108.drop 18) = 573 := by
    have hdk : seq108.drop 18 = true :: false :: seq108.drop 20 := by decide
    have hd1 : seq108.drop 19 = false :: seq108.drop 20 := by decide
    have hc : dotSpin seq108 (seq108.drop 19) = (3) := lag_cert seq108 (seq108.drop 19) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_19]
    decide
  have h_17 : labsEnergyFrom seq108 (seq108.drop 17) = 589 := by
    have hdk : seq108.drop 17 = false :: true :: seq108.drop 19 := by decide
    have hd1 : seq108.drop 18 = true :: seq108.drop 19 := by decide
    have hc : dotSpin seq108 (seq108.drop 18) = (4) := lag_cert seq108 (seq108.drop 18) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_18]
    decide
  have h_16 : labsEnergyFrom seq108 (seq108.drop 16) = 590 := by
    have hdk : seq108.drop 16 = true :: false :: seq108.drop 18 := by decide
    have hd1 : seq108.drop 17 = false :: seq108.drop 18 := by decide
    have hc : dotSpin seq108 (seq108.drop 17) = (-1) := lag_cert seq108 (seq108.drop 17) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_17]
    decide
  have h_15 : labsEnergyFrom seq108 (seq108.drop 15) = 606 := by
    have hdk : seq108.drop 15 = false :: true :: seq108.drop 17 := by decide
    have hd1 : seq108.drop 16 = true :: seq108.drop 17 := by decide
    have hc : dotSpin seq108 (seq108.drop 16) = (-4) := lag_cert seq108 (seq108.drop 16) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_16]
    decide
  have h_14 : labsEnergyFrom seq108 (seq108.drop 14) = 607 := by
    have hdk : seq108.drop 14 = false :: false :: seq108.drop 16 := by decide
    have hd1 : seq108.drop 15 = false :: seq108.drop 16 := by decide
    have hc : dotSpin seq108 (seq108.drop 15) = (1) := lag_cert seq108 (seq108.drop 15) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_15]
    decide
  have h_13 : labsEnergyFrom seq108 (seq108.drop 13) = 607 := by
    have hdk : seq108.drop 13 = true :: false :: seq108.drop 15 := by decide
    have hd1 : seq108.drop 14 = false :: seq108.drop 15 := by decide
    have hc : dotSpin seq108 (seq108.drop 14) = (0) := lag_cert seq108 (seq108.drop 14) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_14]
    decide
  have h_12 : labsEnergyFrom seq108 (seq108.drop 12) = 608 := by
    have hdk : seq108.drop 12 = false :: true :: seq108.drop 14 := by decide
    have hd1 : seq108.drop 13 = true :: seq108.drop 14 := by decide
    have hc : dotSpin seq108 (seq108.drop 13) = (1) := lag_cert seq108 (seq108.drop 13) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_13]
    decide
  have h_11 : labsEnergyFrom seq108 (seq108.drop 11) = 608 := by
    have hdk : seq108.drop 11 = false :: false :: seq108.drop 13 := by decide
    have hd1 : seq108.drop 12 = false :: seq108.drop 13 := by decide
    have hc : dotSpin seq108 (seq108.drop 12) = (0) := lag_cert seq108 (seq108.drop 12) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_12]
    decide
  have h_10 : labsEnergyFrom seq108 (seq108.drop 10) = 609 := by
    have hdk : seq108.drop 10 = false :: false :: seq108.drop 12 := by decide
    have hd1 : seq108.drop 11 = false :: seq108.drop 12 := by decide
    have hc : dotSpin seq108 (seq108.drop 11) = (-1) := lag_cert seq108 (seq108.drop 11) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_11]
    decide
  have h_9 : labsEnergyFrom seq108 (seq108.drop 9) = 613 := by
    have hdk : seq108.drop 9 = true :: false :: seq108.drop 11 := by decide
    have hd1 : seq108.drop 10 = false :: seq108.drop 11 := by decide
    have hc : dotSpin seq108 (seq108.drop 10) = (2) := lag_cert seq108 (seq108.drop 10) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_10]
    decide
  have h_8 : labsEnergyFrom seq108 (seq108.drop 8) = 614 := by
    have hdk : seq108.drop 8 = true :: true :: seq108.drop 10 := by decide
    have hd1 : seq108.drop 9 = true :: seq108.drop 10 := by decide
    have hc : dotSpin seq108 (seq108.drop 9) = (1) := lag_cert seq108 (seq108.drop 9) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_9]
    decide
  have h_7 : labsEnergyFrom seq108 (seq108.drop 7) = 614 := by
    have hdk : seq108.drop 7 = false :: true :: seq108.drop 9 := by decide
    have hd1 : seq108.drop 8 = true :: seq108.drop 9 := by decide
    have hc : dotSpin seq108 (seq108.drop 8) = (0) := lag_cert seq108 (seq108.drop 8) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_8]
    decide
  have h_6 : labsEnergyFrom seq108 (seq108.drop 6) = 615 := by
    have hdk : seq108.drop 6 = false :: false :: seq108.drop 8 := by decide
    have hd1 : seq108.drop 7 = false :: seq108.drop 8 := by decide
    have hc : dotSpin seq108 (seq108.drop 7) = (1) := lag_cert seq108 (seq108.drop 7) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_7]
    decide
  have h_5 : labsEnergyFrom seq108 (seq108.drop 5) = 619 := by
    have hdk : seq108.drop 5 = true :: false :: seq108.drop 7 := by decide
    have hd1 : seq108.drop 6 = false :: seq108.drop 7 := by decide
    have hc : dotSpin seq108 (seq108.drop 6) = (2) := lag_cert seq108 (seq108.drop 6) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_6]
    decide
  have h_4 : labsEnergyFrom seq108 (seq108.drop 4) = 628 := by
    have hdk : seq108.drop 4 = false :: true :: seq108.drop 6 := by decide
    have hd1 : seq108.drop 5 = true :: seq108.drop 6 := by decide
    have hc : dotSpin seq108 (seq108.drop 5) = (3) := lag_cert seq108 (seq108.drop 5) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_5]
    decide
  have h_3 : labsEnergyFrom seq108 (seq108.drop 3) = 664 := by
    have hdk : seq108.drop 3 = true :: false :: seq108.drop 5 := by decide
    have hd1 : seq108.drop 4 = false :: seq108.drop 5 := by decide
    have hc : dotSpin seq108 (seq108.drop 4) = (-6) := lag_cert seq108 (seq108.drop 4) (-6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_4]
    decide
  have h_2 : labsEnergyFrom seq108 (seq108.drop 2) = 665 := by
    have hdk : seq108.drop 2 = true :: true :: seq108.drop 4 := by decide
    have hd1 : seq108.drop 3 = true :: seq108.drop 4 := by decide
    have hc : dotSpin seq108 (seq108.drop 3) = (-1) := lag_cert seq108 (seq108.drop 3) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_3]
    decide
  have h_1 : labsEnergyFrom seq108 (seq108.drop 1) = 665 := by
    have hdk : seq108.drop 1 = false :: true :: seq108.drop 3 := by decide
    have hd1 : seq108.drop 2 = true :: seq108.drop 3 := by decide
    have hc : dotSpin seq108 (seq108.drop 2) = (0) := lag_cert seq108 (seq108.drop 2) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_2]
    decide
  have h_0 : labsEnergyFrom seq108 (seq108.drop 0) = 666 := by
    have hdk : seq108.drop 0 = true :: false :: seq108.drop 2 := by decide
    have hd1 : seq108.drop 1 = false :: seq108.drop 2 := by decide
    have hc : dotSpin seq108 (seq108.drop 1) = (-1) := lag_cert seq108 (seq108.drop 1) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_1]
    decide
  exact h_0

theorem record_N108_verified :
    seq108.length = 108 ∧
    labsEnergy seq108 = 666 ∧
    labsEnergy seq108 < 670 ∧
    seq108.length * seq108.length * 1000 > 2 * labsEnergy seq108 * 8756 := by
  have hlen : seq108.length = 108 := by decide
  have he : labsEnergy seq108 = 666 := seq108_energy_eq
  exact ⟨hlen, he, by omega, by rw [hlen, he]; omega⟩

/-- Improved LABS sequence for N = 114 (E = 761 < BKV 777, hex = 68125A924FEBB3322BF0F5439CE3C). -/
def seq114 : List Bool :=
  [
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

private theorem seq114_energy_eq : labsEnergy seq114 = 761 := by
  have h_113 : labsEnergyFrom seq114 (seq114.drop 113) = 0 := by decide
  have h_112 : labsEnergyFrom seq114 (seq114.drop 112) = 1 := by
    have hdk : seq114.drop 112 = true :: true :: seq114.drop 114 := by decide
    have hd1 : seq114.drop 113 = true :: seq114.drop 114 := by decide
    have hc : dotSpin seq114 (seq114.drop 113) = (-1) := lag_cert seq114 (seq114.drop 113) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_113]
    decide
  have h_111 : labsEnergyFrom seq114 (seq114.drop 111) = 1 := by
    have hdk : seq114.drop 111 = true :: true :: seq114.drop 113 := by decide
    have hd1 : seq114.drop 112 = true :: seq114.drop 113 := by decide
    have hc : dotSpin seq114 (seq114.drop 112) = (0) := lag_cert seq114 (seq114.drop 112) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_112]
    decide
  have h_110 : labsEnergyFrom seq114 (seq114.drop 110) = 2 := by
    have hdk : seq114.drop 110 = true :: true :: seq114.drop 112 := by decide
    have hd1 : seq114.drop 111 = true :: seq114.drop 112 := by decide
    have hc : dotSpin seq114 (seq114.drop 111) = (1) := lag_cert seq114 (seq114.drop 111) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_111]
    decide
  have h_109 : labsEnergyFrom seq114 (seq114.drop 109) = 2 := by
    have hdk : seq114.drop 109 = false :: true :: seq114.drop 111 := by decide
    have hd1 : seq114.drop 110 = true :: seq114.drop 111 := by decide
    have hc : dotSpin seq114 (seq114.drop 110) = (0) := lag_cert seq114 (seq114.drop 110) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_110]
    decide
  have h_108 : labsEnergyFrom seq114 (seq114.drop 108) = 11 := by
    have hdk : seq114.drop 108 = false :: false :: seq114.drop 110 := by decide
    have hd1 : seq114.drop 109 = false :: seq114.drop 110 := by decide
    have hc : dotSpin seq114 (seq114.drop 109) = (3) := lag_cert seq114 (seq114.drop 109) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_109]
    decide
  have h_107 : labsEnergyFrom seq114 (seq114.drop 107) = 11 := by
    have hdk : seq114.drop 107 = false :: false :: seq114.drop 109 := by decide
    have hd1 : seq114.drop 108 = false :: seq114.drop 109 := by decide
    have hc : dotSpin seq114 (seq114.drop 108) = (0) := lag_cert seq114 (seq114.drop 108) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_108]
    decide
  have h_106 : labsEnergyFrom seq114 (seq114.drop 106) = 20 := by
    have hdk : seq114.drop 106 = true :: false :: seq114.drop 108 := by decide
    have hd1 : seq114.drop 107 = false :: seq114.drop 108 := by decide
    have hc : dotSpin seq114 (seq114.drop 107) = (-3) := lag_cert seq114 (seq114.drop 107) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_107]
    decide
  have h_105 : labsEnergyFrom seq114 (seq114.drop 105) = 36 := by
    have hdk : seq114.drop 105 = true :: true :: seq114.drop 107 := by decide
    have hd1 : seq114.drop 106 = true :: seq114.drop 107 := by decide
    have hc : dotSpin seq114 (seq114.drop 106) = (-4) := lag_cert seq114 (seq114.drop 106) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_106]
    decide
  have h_104 : labsEnergyFrom seq114 (seq114.drop 104) = 61 := by
    have hdk : seq114.drop 104 = true :: true :: seq114.drop 106 := by decide
    have hd1 : seq114.drop 105 = true :: seq114.drop 106 := by decide
    have hc : dotSpin seq114 (seq114.drop 105) = (-5) := lag_cert seq114 (seq114.drop 105) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_105]
    decide
  have h_103 : labsEnergyFrom seq114 (seq114.drop 103) = 65 := by
    have hdk : seq114.drop 103 = false :: true :: seq114.drop 105 := by decide
    have hd1 : seq114.drop 104 = true :: seq114.drop 105 := by decide
    have hc : dotSpin seq114 (seq114.drop 104) = (-2) := lag_cert seq114 (seq114.drop 104) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_104]
    decide
  have h_102 : labsEnergyFrom seq114 (seq114.drop 102) = 66 := by
    have hdk : seq114.drop 102 = false :: false :: seq114.drop 104 := by decide
    have hd1 : seq114.drop 103 = false :: seq114.drop 104 := by decide
    have hc : dotSpin seq114 (seq114.drop 103) = (-1) := lag_cert seq114 (seq114.drop 103) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_103]
    decide
  have h_101 : labsEnergyFrom seq114 (seq114.drop 101) = 70 := by
    have hdk : seq114.drop 101 = true :: false :: seq114.drop 103 := by decide
    have hd1 : seq114.drop 102 = false :: seq114.drop 103 := by decide
    have hc : dotSpin seq114 (seq114.drop 102) = (2) := lag_cert seq114 (seq114.drop 102) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_102]
    decide
  have h_100 : labsEnergyFrom seq114 (seq114.drop 100) = 79 := by
    have hdk : seq114.drop 100 = true :: true :: seq114.drop 102 := by decide
    have hd1 : seq114.drop 101 = true :: seq114.drop 102 := by decide
    have hc : dotSpin seq114 (seq114.drop 101) = (-3) := lag_cert seq114 (seq114.drop 101) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_101]
    decide
  have h_99 : labsEnergyFrom seq114 (seq114.drop 99) = 79 := by
    have hdk : seq114.drop 99 = true :: true :: seq114.drop 101 := by decide
    have hd1 : seq114.drop 100 = true :: seq114.drop 101 := by decide
    have hc : dotSpin seq114 (seq114.drop 100) = (0) := lag_cert seq114 (seq114.drop 100) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_100]
    decide
  have h_98 : labsEnergyFrom seq114 (seq114.drop 98) = 80 := by
    have hdk : seq114.drop 98 = false :: true :: seq114.drop 100 := by decide
    have hd1 : seq114.drop 99 = true :: seq114.drop 100 := by decide
    have hc : dotSpin seq114 (seq114.drop 99) = (1) := lag_cert seq114 (seq114.drop 99) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_99]
    decide
  have h_97 : labsEnergyFrom seq114 (seq114.drop 97) = 84 := by
    have hdk : seq114.drop 97 = false :: false :: seq114.drop 99 := by decide
    have hd1 : seq114.drop 98 = false :: seq114.drop 99 := by decide
    have hc : dotSpin seq114 (seq114.drop 98) = (-2) := lag_cert seq114 (seq114.drop 98) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_98]
    decide
  have h_96 : labsEnergyFrom seq114 (seq114.drop 96) = 85 := by
    have hdk : seq114.drop 96 = true :: false :: seq114.drop 98 := by decide
    have hd1 : seq114.drop 97 = false :: seq114.drop 98 := by decide
    have hc : dotSpin seq114 (seq114.drop 97) = (-1) := lag_cert seq114 (seq114.drop 97) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_97]
    decide
  have h_95 : labsEnergyFrom seq114 (seq114.drop 95) = 101 := by
    have hdk : seq114.drop 95 = true :: true :: seq114.drop 97 := by decide
    have hd1 : seq114.drop 96 = true :: seq114.drop 97 := by decide
    have hc : dotSpin seq114 (seq114.drop 96) = (-4) := lag_cert seq114 (seq114.drop 96) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_96]
    decide
  have h_94 : labsEnergyFrom seq114 (seq114.drop 94) = 102 := by
    have hdk : seq114.drop 94 = true :: true :: seq114.drop 96 := by decide
    have hd1 : seq114.drop 95 = true :: seq114.drop 96 := by decide
    have hc : dotSpin seq114 (seq114.drop 95) = (-1) := lag_cert seq114 (seq114.drop 95) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_95]
    decide
  have h_93 : labsEnergyFrom seq114 (seq114.drop 93) = 102 := by
    have hdk : seq114.drop 93 = false :: true :: seq114.drop 95 := by decide
    have hd1 : seq114.drop 94 = true :: seq114.drop 95 := by decide
    have hc : dotSpin seq114 (seq114.drop 94) = (0) := lag_cert seq114 (seq114.drop 94) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_94]
    decide
  have h_92 : labsEnergyFrom seq114 (seq114.drop 92) = 111 := by
    have hdk : seq114.drop 92 = false :: false :: seq114.drop 94 := by decide
    have hd1 : seq114.drop 93 = false :: seq114.drop 94 := by decide
    have hc : dotSpin seq114 (seq114.drop 93) = (3) := lag_cert seq114 (seq114.drop 93) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_93]
    decide
  have h_91 : labsEnergyFrom seq114 (seq114.drop 91) = 111 := by
    have hdk : seq114.drop 91 = false :: false :: seq114.drop 93 := by decide
    have hd1 : seq114.drop 92 = false :: seq114.drop 93 := by decide
    have hc : dotSpin seq114 (seq114.drop 92) = (0) := lag_cert seq114 (seq114.drop 92) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_92]
    decide
  have h_90 : labsEnergyFrom seq114 (seq114.drop 90) = 112 := by
    have hdk : seq114.drop 90 = false :: false :: seq114.drop 92 := by decide
    have hd1 : seq114.drop 91 = false :: seq114.drop 92 := by decide
    have hc : dotSpin seq114 (seq114.drop 91) = (-1) := lag_cert seq114 (seq114.drop 91) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_91]
    decide
  have h_89 : labsEnergyFrom seq114 (seq114.drop 89) = 112 := by
    have hdk : seq114.drop 89 = true :: false :: seq114.drop 91 := by decide
    have hd1 : seq114.drop 90 = false :: seq114.drop 91 := by decide
    have hc : dotSpin seq114 (seq114.drop 90) = (0) := lag_cert seq114 (seq114.drop 90) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_90]
    decide
  have h_88 : labsEnergyFrom seq114 (seq114.drop 88) = 161 := by
    have hdk : seq114.drop 88 = false :: true :: seq114.drop 90 := by decide
    have hd1 : seq114.drop 89 = true :: seq114.drop 90 := by decide
    have hc : dotSpin seq114 (seq114.drop 89) = (-7) := lag_cert seq114 (seq114.drop 89) (-7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_89]
    decide
  have h_87 : labsEnergyFrom seq114 (seq114.drop 87) = 165 := by
    have hdk : seq114.drop 87 = true :: false :: seq114.drop 89 := by decide
    have hd1 : seq114.drop 88 = false :: seq114.drop 89 := by decide
    have hc : dotSpin seq114 (seq114.drop 88) = (-2) := lag_cert seq114 (seq114.drop 88) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_88]
    decide
  have h_86 : labsEnergyFrom seq114 (seq114.drop 86) = 174 := by
    have hdk : seq114.drop 86 = false :: true :: seq114.drop 88 := by decide
    have hd1 : seq114.drop 87 = true :: seq114.drop 88 := by decide
    have hc : dotSpin seq114 (seq114.drop 87) = (-3) := lag_cert seq114 (seq114.drop 87) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_87]
    decide
  have h_85 : labsEnergyFrom seq114 (seq114.drop 85) = 174 := by
    have hdk : seq114.drop 85 = true :: false :: seq114.drop 87 := by decide
    have hd1 : seq114.drop 86 = false :: seq114.drop 87 := by decide
    have hc : dotSpin seq114 (seq114.drop 86) = (0) := lag_cert seq114 (seq114.drop 86) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_86]
    decide
  have h_84 : labsEnergyFrom seq114 (seq114.drop 84) = 183 := by
    have hdk : seq114.drop 84 = false :: true :: seq114.drop 86 := by decide
    have hd1 : seq114.drop 85 = true :: seq114.drop 86 := by decide
    have hc : dotSpin seq114 (seq114.drop 85) = (3) := lag_cert seq114 (seq114.drop 85) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_85]
    decide
  have h_83 : labsEnergyFrom seq114 (seq114.drop 83) = 183 := by
    have hdk : seq114.drop 83 = true :: false :: seq114.drop 85 := by decide
    have hd1 : seq114.drop 84 = false :: seq114.drop 85 := by decide
    have hc : dotSpin seq114 (seq114.drop 84) = (0) := lag_cert seq114 (seq114.drop 84) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_84]
    decide
  have h_82 : labsEnergyFrom seq114 (seq114.drop 82) = 184 := by
    have hdk : seq114.drop 82 = true :: true :: seq114.drop 84 := by decide
    have hd1 : seq114.drop 83 = true :: seq114.drop 84 := by decide
    have hc : dotSpin seq114 (seq114.drop 83) = (1) := lag_cert seq114 (seq114.drop 83) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_83]
    decide
  have h_81 : labsEnergyFrom seq114 (seq114.drop 81) = 184 := by
    have hdk : seq114.drop 81 = true :: true :: seq114.drop 83 := by decide
    have hd1 : seq114.drop 82 = true :: seq114.drop 83 := by decide
    have hc : dotSpin seq114 (seq114.drop 82) = (0) := lag_cert seq114 (seq114.drop 82) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_82]
    decide
  have h_80 : labsEnergyFrom seq114 (seq114.drop 80) = 193 := by
    have hdk : seq114.drop 80 = true :: true :: seq114.drop 82 := by decide
    have hd1 : seq114.drop 81 = true :: seq114.drop 82 := by decide
    have hc : dotSpin seq114 (seq114.drop 81) = (3) := lag_cert seq114 (seq114.drop 81) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_81]
    decide
  have h_79 : labsEnergyFrom seq114 (seq114.drop 79) = 193 := by
    have hdk : seq114.drop 79 = false :: true :: seq114.drop 81 := by decide
    have hd1 : seq114.drop 80 = true :: seq114.drop 81 := by decide
    have hc : dotSpin seq114 (seq114.drop 80) = (0) := lag_cert seq114 (seq114.drop 80) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_80]
    decide
  have h_78 : labsEnergyFrom seq114 (seq114.drop 78) = 194 := by
    have hdk : seq114.drop 78 = false :: false :: seq114.drop 80 := by decide
    have hd1 : seq114.drop 79 = false :: seq114.drop 80 := by decide
    have hc : dotSpin seq114 (seq114.drop 79) = (1) := lag_cert seq114 (seq114.drop 79) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_79]
    decide
  have h_77 : labsEnergyFrom seq114 (seq114.drop 77) = 198 := by
    have hdk : seq114.drop 77 = false :: false :: seq114.drop 79 := by decide
    have hd1 : seq114.drop 78 = false :: seq114.drop 79 := by decide
    have hc : dotSpin seq114 (seq114.drop 78) = (-2) := lag_cert seq114 (seq114.drop 78) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_78]
    decide
  have h_76 : labsEnergyFrom seq114 (seq114.drop 76) = 199 := by
    have hdk : seq114.drop 76 = false :: false :: seq114.drop 78 := by decide
    have hd1 : seq114.drop 77 = false :: seq114.drop 78 := by decide
    have hc : dotSpin seq114 (seq114.drop 77) = (1) := lag_cert seq114 (seq114.drop 77) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_77]
    decide
  have h_75 : labsEnergyFrom seq114 (seq114.drop 75) = 199 := by
    have hdk : seq114.drop 75 = true :: false :: seq114.drop 77 := by decide
    have hd1 : seq114.drop 76 = false :: seq114.drop 77 := by decide
    have hc : dotSpin seq114 (seq114.drop 76) = (0) := lag_cert seq114 (seq114.drop 76) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_76]
    decide
  have h_74 : labsEnergyFrom seq114 (seq114.drop 74) = 208 := by
    have hdk : seq114.drop 74 = true :: true :: seq114.drop 76 := by decide
    have hd1 : seq114.drop 75 = true :: seq114.drop 76 := by decide
    have hc : dotSpin seq114 (seq114.drop 75) = (-3) := lag_cert seq114 (seq114.drop 75) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_75]
    decide
  have h_73 : labsEnergyFrom seq114 (seq114.drop 73) = 212 := by
    have hdk : seq114.drop 73 = true :: true :: seq114.drop 75 := by decide
    have hd1 : seq114.drop 74 = true :: seq114.drop 75 := by decide
    have hc : dotSpin seq114 (seq114.drop 74) = (2) := lag_cert seq114 (seq114.drop 74) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_74]
    decide
  have h_72 : labsEnergyFrom seq114 (seq114.drop 72) = 213 := by
    have hdk : seq114.drop 72 = true :: true :: seq114.drop 74 := by decide
    have hd1 : seq114.drop 73 = true :: seq114.drop 74 := by decide
    have hc : dotSpin seq114 (seq114.drop 73) = (-1) := lag_cert seq114 (seq114.drop 73) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_73]
    decide
  have h_71 : labsEnergyFrom seq114 (seq114.drop 71) = 229 := by
    have hdk : seq114.drop 71 = true :: true :: seq114.drop 73 := by decide
    have hd1 : seq114.drop 72 = true :: seq114.drop 73 := by decide
    have hc : dotSpin seq114 (seq114.drop 72) = (4) := lag_cert seq114 (seq114.drop 72) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_72]
    decide
  have h_70 : labsEnergyFrom seq114 (seq114.drop 70) = 230 := by
    have hdk : seq114.drop 70 = true :: true :: seq114.drop 72 := by decide
    have hd1 : seq114.drop 71 = true :: seq114.drop 72 := by decide
    have hc : dotSpin seq114 (seq114.drop 71) = (1) := lag_cert seq114 (seq114.drop 71) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_71]
    decide
  have h_69 : labsEnergyFrom seq114 (seq114.drop 69) = 230 := by
    have hdk : seq114.drop 69 = false :: true :: seq114.drop 71 := by decide
    have hd1 : seq114.drop 70 = true :: seq114.drop 71 := by decide
    have hc : dotSpin seq114 (seq114.drop 70) = (0) := lag_cert seq114 (seq114.drop 70) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_70]
    decide
  have h_68 : labsEnergyFrom seq114 (seq114.drop 68) = 239 := by
    have hdk : seq114.drop 68 = true :: false :: seq114.drop 70 := by decide
    have hd1 : seq114.drop 69 = false :: seq114.drop 70 := by decide
    have hc : dotSpin seq114 (seq114.drop 69) = (3) := lag_cert seq114 (seq114.drop 69) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_69]
    decide
  have h_67 : labsEnergyFrom seq114 (seq114.drop 67) = 243 := by
    have hdk : seq114.drop 67 = false :: true :: seq114.drop 69 := by decide
    have hd1 : seq114.drop 68 = true :: seq114.drop 69 := by decide
    have hc : dotSpin seq114 (seq114.drop 68) = (-2) := lag_cert seq114 (seq114.drop 68) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_68]
    decide
  have h_66 : labsEnergyFrom seq114 (seq114.drop 66) = 252 := by
    have hdk : seq114.drop 66 = true :: false :: seq114.drop 68 := by decide
    have hd1 : seq114.drop 67 = false :: seq114.drop 68 := by decide
    have hc : dotSpin seq114 (seq114.drop 67) = (-3) := lag_cert seq114 (seq114.drop 67) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_67]
    decide
  have h_65 : labsEnergyFrom seq114 (seq114.drop 65) = 256 := by
    have hdk : seq114.drop 65 = false :: true :: seq114.drop 67 := by decide
    have hd1 : seq114.drop 66 = true :: seq114.drop 67 := by decide
    have hc : dotSpin seq114 (seq114.drop 66) = (-2) := lag_cert seq114 (seq114.drop 66) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_66]
    decide
  have h_64 : labsEnergyFrom seq114 (seq114.drop 64) = 265 := by
    have hdk : seq114.drop 64 = false :: false :: seq114.drop 66 := by decide
    have hd1 : seq114.drop 65 = false :: seq114.drop 66 := by decide
    have hc : dotSpin seq114 (seq114.drop 65) = (-3) := lag_cert seq114 (seq114.drop 65) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_65]
    decide
  have h_63 : labsEnergyFrom seq114 (seq114.drop 63) = 269 := by
    have hdk : seq114.drop 63 = false :: false :: seq114.drop 65 := by decide
    have hd1 : seq114.drop 64 = false :: seq114.drop 65 := by decide
    have hc : dotSpin seq114 (seq114.drop 64) = (2) := lag_cert seq114 (seq114.drop 64) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_64]
    decide
  have h_62 : labsEnergyFrom seq114 (seq114.drop 62) = 294 := by
    have hdk : seq114.drop 62 = true :: false :: seq114.drop 64 := by decide
    have hd1 : seq114.drop 63 = false :: seq114.drop 64 := by decide
    have hc : dotSpin seq114 (seq114.drop 63) = (5) := lag_cert seq114 (seq114.drop 63) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_63]
    decide
  have h_61 : labsEnergyFrom seq114 (seq114.drop 61) = 298 := by
    have hdk : seq114.drop 61 = false :: true :: seq114.drop 63 := by decide
    have hd1 : seq114.drop 62 = true :: seq114.drop 63 := by decide
    have hc : dotSpin seq114 (seq114.drop 62) = (-2) := lag_cert seq114 (seq114.drop 62) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_62]
    decide
  have h_60 : labsEnergyFrom seq114 (seq114.drop 60) = 299 := by
    have hdk : seq114.drop 60 = false :: false :: seq114.drop 62 := by decide
    have hd1 : seq114.drop 61 = false :: seq114.drop 62 := by decide
    have hc : dotSpin seq114 (seq114.drop 61) = (-1) := lag_cert seq114 (seq114.drop 61) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_61]
    decide
  have h_59 : labsEnergyFrom seq114 (seq114.drop 59) = 299 := by
    have hdk : seq114.drop 59 = true :: false :: seq114.drop 61 := by decide
    have hd1 : seq114.drop 60 = false :: seq114.drop 61 := by decide
    have hc : dotSpin seq114 (seq114.drop 60) = (0) := lag_cert seq114 (seq114.drop 60) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_60]
    decide
  have h_58 : labsEnergyFrom seq114 (seq114.drop 58) = 308 := by
    have hdk : seq114.drop 58 = true :: true :: seq114.drop 60 := by decide
    have hd1 : seq114.drop 59 = true :: seq114.drop 60 := by decide
    have hc : dotSpin seq114 (seq114.drop 59) = (-3) := lag_cert seq114 (seq114.drop 59) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_59]
    decide
  have h_57 : labsEnergyFrom seq114 (seq114.drop 57) = 344 := by
    have hdk : seq114.drop 57 = false :: true :: seq114.drop 59 := by decide
    have hd1 : seq114.drop 58 = true :: seq114.drop 59 := by decide
    have hc : dotSpin seq114 (seq114.drop 58) = (6) := lag_cert seq114 (seq114.drop 58) (6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_58]
    decide
  have h_56 : labsEnergyFrom seq114 (seq114.drop 56) = 353 := by
    have hdk : seq114.drop 56 = false :: false :: seq114.drop 58 := by decide
    have hd1 : seq114.drop 57 = false :: seq114.drop 58 := by decide
    have hc : dotSpin seq114 (seq114.drop 57) = (3) := lag_cert seq114 (seq114.drop 57) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_57]
    decide
  have h_55 : labsEnergyFrom seq114 (seq114.drop 55) = 353 := by
    have hdk : seq114.drop 55 = true :: false :: seq114.drop 57 := by decide
    have hd1 : seq114.drop 56 = false :: seq114.drop 57 := by decide
    have hc : dotSpin seq114 (seq114.drop 56) = (0) := lag_cert seq114 (seq114.drop 56) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_56]
    decide
  have h_54 : labsEnergyFrom seq114 (seq114.drop 54) = 354 := by
    have hdk : seq114.drop 54 = true :: true :: seq114.drop 56 := by decide
    have hd1 : seq114.drop 55 = true :: seq114.drop 56 := by decide
    have hc : dotSpin seq114 (seq114.drop 55) = (1) := lag_cert seq114 (seq114.drop 55) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_55]
    decide
  have h_53 : labsEnergyFrom seq114 (seq114.drop 53) = 358 := by
    have hdk : seq114.drop 53 = false :: true :: seq114.drop 55 := by decide
    have hd1 : seq114.drop 54 = true :: seq114.drop 55 := by decide
    have hc : dotSpin seq114 (seq114.drop 54) = (2) := lag_cert seq114 (seq114.drop 54) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_54]
    decide
  have h_52 : labsEnergyFrom seq114 (seq114.drop 52) = 367 := by
    have hdk : seq114.drop 52 = false :: false :: seq114.drop 54 := by decide
    have hd1 : seq114.drop 53 = false :: seq114.drop 54 := by decide
    have hc : dotSpin seq114 (seq114.drop 53) = (3) := lag_cert seq114 (seq114.drop 53) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_53]
    decide
  have h_51 : labsEnergyFrom seq114 (seq114.drop 51) = 383 := by
    have hdk : seq114.drop 51 = true :: false :: seq114.drop 53 := by decide
    have hd1 : seq114.drop 52 = false :: seq114.drop 53 := by decide
    have hc : dotSpin seq114 (seq114.drop 52) = (-4) := lag_cert seq114 (seq114.drop 52) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_52]
    decide
  have h_50 : labsEnergyFrom seq114 (seq114.drop 50) = 384 := by
    have hdk : seq114.drop 50 = true :: true :: seq114.drop 52 := by decide
    have hd1 : seq114.drop 51 = true :: seq114.drop 52 := by decide
    have hc : dotSpin seq114 (seq114.drop 51) = (1) := lag_cert seq114 (seq114.drop 51) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_51]
    decide
  have h_49 : labsEnergyFrom seq114 (seq114.drop 49) = 400 := by
    have hdk : seq114.drop 49 = false :: true :: seq114.drop 51 := by decide
    have hd1 : seq114.drop 50 = true :: seq114.drop 51 := by decide
    have hc : dotSpin seq114 (seq114.drop 50) = (-4) := lag_cert seq114 (seq114.drop 50) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_50]
    decide
  have h_48 : labsEnergyFrom seq114 (seq114.drop 48) = 409 := by
    have hdk : seq114.drop 48 = true :: false :: seq114.drop 50 := by decide
    have hd1 : seq114.drop 49 = false :: seq114.drop 50 := by decide
    have hc : dotSpin seq114 (seq114.drop 49) = (-3) := lag_cert seq114 (seq114.drop 49) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_49]
    decide
  have h_47 : labsEnergyFrom seq114 (seq114.drop 47) = 409 := by
    have hdk : seq114.drop 47 = true :: true :: seq114.drop 49 := by decide
    have hd1 : seq114.drop 48 = true :: seq114.drop 49 := by decide
    have hc : dotSpin seq114 (seq114.drop 48) = (0) := lag_cert seq114 (seq114.drop 48) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_48]
    decide
  have h_46 : labsEnergyFrom seq114 (seq114.drop 46) = 418 := by
    have hdk : seq114.drop 46 = true :: true :: seq114.drop 48 := by decide
    have hd1 : seq114.drop 47 = true :: seq114.drop 48 := by decide
    have hc : dotSpin seq114 (seq114.drop 47) = (-3) := lag_cert seq114 (seq114.drop 47) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_47]
    decide
  have h_45 : labsEnergyFrom seq114 (seq114.drop 45) = 418 := by
    have hdk : seq114.drop 45 = false :: true :: seq114.drop 47 := by decide
    have hd1 : seq114.drop 46 = true :: seq114.drop 47 := by decide
    have hc : dotSpin seq114 (seq114.drop 46) = (0) := lag_cert seq114 (seq114.drop 46) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_46]
    decide
  have h_44 : labsEnergyFrom seq114 (seq114.drop 44) = 427 := by
    have hdk : seq114.drop 44 = true :: false :: seq114.drop 46 := by decide
    have hd1 : seq114.drop 45 = false :: seq114.drop 46 := by decide
    have hc : dotSpin seq114 (seq114.drop 45) = (3) := lag_cert seq114 (seq114.drop 45) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_45]
    decide
  have h_43 : labsEnergyFrom seq114 (seq114.drop 43) = 431 := by
    have hdk : seq114.drop 43 = false :: true :: seq114.drop 45 := by decide
    have hd1 : seq114.drop 44 = true :: seq114.drop 45 := by decide
    have hc : dotSpin seq114 (seq114.drop 44) = (2) := lag_cert seq114 (seq114.drop 44) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_44]
    decide
  have h_42 : labsEnergyFrom seq114 (seq114.drop 42) = 440 := by
    have hdk : seq114.drop 42 = true :: false :: seq114.drop 44 := by decide
    have hd1 : seq114.drop 43 = false :: seq114.drop 44 := by decide
    have hc : dotSpin seq114 (seq114.drop 43) = (-3) := lag_cert seq114 (seq114.drop 43) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_43]
    decide
  have h_41 : labsEnergyFrom seq114 (seq114.drop 41) = 444 := by
    have hdk : seq114.drop 41 = true :: true :: seq114.drop 43 := by decide
    have hd1 : seq114.drop 42 = true :: seq114.drop 43 := by decide
    have hc : dotSpin seq114 (seq114.drop 42) = (-2) := lag_cert seq114 (seq114.drop 42) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_42]
    decide
  have h_40 : labsEnergyFrom seq114 (seq114.drop 40) = 445 := by
    have hdk : seq114.drop 40 = true :: true :: seq114.drop 42 := by decide
    have hd1 : seq114.drop 41 = true :: seq114.drop 42 := by decide
    have hc : dotSpin seq114 (seq114.drop 41) = (-1) := lag_cert seq114 (seq114.drop 41) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_41]
    decide
  have h_39 : labsEnergyFrom seq114 (seq114.drop 39) = 445 := by
    have hdk : seq114.drop 39 = true :: true :: seq114.drop 41 := by decide
    have hd1 : seq114.drop 40 = true :: seq114.drop 41 := by decide
    have hc : dotSpin seq114 (seq114.drop 40) = (0) := lag_cert seq114 (seq114.drop 40) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_40]
    decide
  have h_38 : labsEnergyFrom seq114 (seq114.drop 38) = 454 := by
    have hdk : seq114.drop 38 = true :: true :: seq114.drop 40 := by decide
    have hd1 : seq114.drop 39 = true :: seq114.drop 40 := by decide
    have hc : dotSpin seq114 (seq114.drop 39) = (-3) := lag_cert seq114 (seq114.drop 39) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_39]
    decide
  have h_37 : labsEnergyFrom seq114 (seq114.drop 37) = 458 := by
    have hdk : seq114.drop 37 = true :: true :: seq114.drop 39 := by decide
    have hd1 : seq114.drop 38 = true :: seq114.drop 39 := by decide
    have hc : dotSpin seq114 (seq114.drop 38) = (-2) := lag_cert seq114 (seq114.drop 38) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_38]
    decide
  have h_36 : labsEnergyFrom seq114 (seq114.drop 36) = 467 := by
    have hdk : seq114.drop 36 = true :: true :: seq114.drop 38 := by decide
    have hd1 : seq114.drop 37 = true :: seq114.drop 38 := by decide
    have hc : dotSpin seq114 (seq114.drop 37) = (-3) := lag_cert seq114 (seq114.drop 37) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_37]
    decide
  have h_35 : labsEnergyFrom seq114 (seq114.drop 35) = 483 := by
    have hdk : seq114.drop 35 = false :: true :: seq114.drop 37 := by decide
    have hd1 : seq114.drop 36 = true :: seq114.drop 37 := by decide
    have hc : dotSpin seq114 (seq114.drop 36) = (-4) := lag_cert seq114 (seq114.drop 36) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_36]
    decide
  have h_34 : labsEnergyFrom seq114 (seq114.drop 34) = 508 := by
    have hdk : seq114.drop 34 = false :: false :: seq114.drop 36 := by decide
    have hd1 : seq114.drop 35 = false :: seq114.drop 36 := by decide
    have hc : dotSpin seq114 (seq114.drop 35) = (5) := lag_cert seq114 (seq114.drop 35) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_35]
    decide
  have h_33 : labsEnergyFrom seq114 (seq114.drop 33) = 512 := by
    have hdk : seq114.drop 33 = true :: false :: seq114.drop 35 := by decide
    have hd1 : seq114.drop 34 = false :: seq114.drop 35 := by decide
    have hc : dotSpin seq114 (seq114.drop 34) = (-2) := lag_cert seq114 (seq114.drop 34) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_34]
    decide
  have h_32 : labsEnergyFrom seq114 (seq114.drop 32) = 513 := by
    have hdk : seq114.drop 32 = false :: true :: seq114.drop 34 := by decide
    have hd1 : seq114.drop 33 = true :: seq114.drop 34 := by decide
    have hc : dotSpin seq114 (seq114.drop 33) = (-1) := lag_cert seq114 (seq114.drop 33) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_33]
    decide
  have h_31 : labsEnergyFrom seq114 (seq114.drop 31) = 517 := by
    have hdk : seq114.drop 31 = false :: false :: seq114.drop 33 := by decide
    have hd1 : seq114.drop 32 = false :: seq114.drop 33 := by decide
    have hc : dotSpin seq114 (seq114.drop 32) = (2) := lag_cert seq114 (seq114.drop 32) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_32]
    decide
  have h_30 : labsEnergyFrom seq114 (seq114.drop 30) = 542 := by
    have hdk : seq114.drop 30 = true :: false :: seq114.drop 32 := by decide
    have hd1 : seq114.drop 31 = false :: seq114.drop 32 := by decide
    have hc : dotSpin seq114 (seq114.drop 31) = (5) := lag_cert seq114 (seq114.drop 31) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_31]
    decide
  have h_29 : labsEnergyFrom seq114 (seq114.drop 29) = 546 := by
    have hdk : seq114.drop 29 = false :: true :: seq114.drop 31 := by decide
    have hd1 : seq114.drop 30 = true :: seq114.drop 31 := by decide
    have hc : dotSpin seq114 (seq114.drop 30) = (-2) := lag_cert seq114 (seq114.drop 30) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_30]
    decide
  have h_28 : labsEnergyFrom seq114 (seq114.drop 28) = 555 := by
    have hdk : seq114.drop 28 = false :: false :: seq114.drop 30 := by decide
    have hd1 : seq114.drop 29 = false :: seq114.drop 30 := by decide
    have hc : dotSpin seq114 (seq114.drop 29) = (3) := lag_cert seq114 (seq114.drop 29) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_29]
    decide
  have h_27 : labsEnergyFrom seq114 (seq114.drop 27) = 559 := by
    have hdk : seq114.drop 27 = true :: false :: seq114.drop 29 := by decide
    have hd1 : seq114.drop 28 = false :: seq114.drop 29 := by decide
    have hc : dotSpin seq114 (seq114.drop 28) = (2) := lag_cert seq114 (seq114.drop 28) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_28]
    decide
  have h_26 : labsEnergyFrom seq114 (seq114.drop 26) = 608 := by
    have hdk : seq114.drop 26 = false :: true :: seq114.drop 28 := by decide
    have hd1 : seq114.drop 27 = true :: seq114.drop 28 := by decide
    have hc : dotSpin seq114 (seq114.drop 27) = (-7) := lag_cert seq114 (seq114.drop 27) (-7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_27]
    decide
  have h_25 : labsEnergyFrom seq114 (seq114.drop 25) = 624 := by
    have hdk : seq114.drop 25 = false :: false :: seq114.drop 27 := by decide
    have hd1 : seq114.drop 26 = false :: seq114.drop 27 := by decide
    have hc : dotSpin seq114 (seq114.drop 26) = (4) := lag_cert seq114 (seq114.drop 26) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_26]
    decide
  have h_24 : labsEnergyFrom seq114 (seq114.drop 24) = 625 := by
    have hdk : seq114.drop 24 = true :: false :: seq114.drop 26 := by decide
    have hd1 : seq114.drop 25 = false :: seq114.drop 26 := by decide
    have hc : dotSpin seq114 (seq114.drop 25) = (1) := lag_cert seq114 (seq114.drop 25) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_25]
    decide
  have h_23 : labsEnergyFrom seq114 (seq114.drop 23) = 629 := by
    have hdk : seq114.drop 23 = false :: true :: seq114.drop 25 := by decide
    have hd1 : seq114.drop 24 = true :: seq114.drop 25 := by decide
    have hc : dotSpin seq114 (seq114.drop 24) = (2) := lag_cert seq114 (seq114.drop 24) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_24]
    decide
  have h_22 : labsEnergyFrom seq114 (seq114.drop 22) = 630 := by
    have hdk : seq114.drop 22 = true :: false :: seq114.drop 24 := by decide
    have hd1 : seq114.drop 23 = false :: seq114.drop 24 := by decide
    have hc : dotSpin seq114 (seq114.drop 23) = (-1) := lag_cert seq114 (seq114.drop 23) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_23]
    decide
  have h_21 : labsEnergyFrom seq114 (seq114.drop 21) = 634 := by
    have hdk : seq114.drop 21 = false :: true :: seq114.drop 23 := by decide
    have hd1 : seq114.drop 22 = true :: seq114.drop 23 := by decide
    have hc : dotSpin seq114 (seq114.drop 22) = (-2) := lag_cert seq114 (seq114.drop 22) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_22]
    decide
  have h_20 : labsEnergyFrom seq114 (seq114.drop 20) = 635 := by
    have hdk : seq114.drop 20 = true :: false :: seq114.drop 22 := by decide
    have hd1 : seq114.drop 21 = false :: seq114.drop 22 := by decide
    have hc : dotSpin seq114 (seq114.drop 21) = (-1) := lag_cert seq114 (seq114.drop 21) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_21]
    decide
  have h_19 : labsEnergyFrom seq114 (seq114.drop 19) = 671 := by
    have hdk : seq114.drop 19 = true :: true :: seq114.drop 21 := by decide
    have hd1 : seq114.drop 20 = true :: seq114.drop 21 := by decide
    have hc : dotSpin seq114 (seq114.drop 20) = (-6) := lag_cert seq114 (seq114.drop 20) (-6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_20]
    decide
  have h_18 : labsEnergyFrom seq114 (seq114.drop 18) = 672 := by
    have hdk : seq114.drop 18 = false :: true :: seq114.drop 20 := by decide
    have hd1 : seq114.drop 19 = true :: seq114.drop 20 := by decide
    have hc : dotSpin seq114 (seq114.drop 19) = (-1) := lag_cert seq114 (seq114.drop 19) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_19]
    decide
  have h_17 : labsEnergyFrom seq114 (seq114.drop 17) = 676 := by
    have hdk : seq114.drop 17 = true :: false :: seq114.drop 19 := by decide
    have hd1 : seq114.drop 18 = false :: seq114.drop 19 := by decide
    have hc : dotSpin seq114 (seq114.drop 18) = (-2) := lag_cert seq114 (seq114.drop 18) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_18]
    decide
  have h_16 : labsEnergyFrom seq114 (seq114.drop 16) = 677 := by
    have hdk : seq114.drop 16 = false :: true :: seq114.drop 18 := by decide
    have hd1 : seq114.drop 17 = true :: seq114.drop 18 := by decide
    have hc : dotSpin seq114 (seq114.drop 17) = (-1) := lag_cert seq114 (seq114.drop 17) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_17]
    decide
  have h_15 : labsEnergyFrom seq114 (seq114.drop 15) = 693 := by
    have hdk : seq114.drop 15 = false :: false :: seq114.drop 17 := by decide
    have hd1 : seq114.drop 16 = false :: seq114.drop 17 := by decide
    have hc : dotSpin seq114 (seq114.drop 16) = (4) := lag_cert seq114 (seq114.drop 16) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_16]
    decide
  have h_14 : labsEnergyFrom seq114 (seq114.drop 14) = 702 := by
    have hdk : seq114.drop 14 = true :: false :: seq114.drop 16 := by decide
    have hd1 : seq114.drop 15 = false :: seq114.drop 16 := by decide
    have hc : dotSpin seq114 (seq114.drop 15) = (-3) := lag_cert seq114 (seq114.drop 15) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_15]
    decide
  have h_13 : labsEnergyFrom seq114 (seq114.drop 13) = 706 := by
    have hdk : seq114.drop 13 = false :: true :: seq114.drop 15 := by decide
    have hd1 : seq114.drop 14 = true :: seq114.drop 15 := by decide
    have hc : dotSpin seq114 (seq114.drop 14) = (-2) := lag_cert seq114 (seq114.drop 14) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_14]
    decide
  have h_12 : labsEnergyFrom seq114 (seq114.drop 12) = 707 := by
    have hdk : seq114.drop 12 = false :: false :: seq114.drop 14 := by decide
    have hd1 : seq114.drop 13 = false :: seq114.drop 14 := by decide
    have hc : dotSpin seq114 (seq114.drop 13) = (1) := lag_cert seq114 (seq114.drop 13) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_13]
    decide
  have h_11 : labsEnergyFrom seq114 (seq114.drop 11) = 707 := by
    have hdk : seq114.drop 11 = true :: false :: seq114.drop 13 := by decide
    have hd1 : seq114.drop 12 = false :: seq114.drop 13 := by decide
    have hc : dotSpin seq114 (seq114.drop 12) = (0) := lag_cert seq114 (seq114.drop 12) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_12]
    decide
  have h_10 : labsEnergyFrom seq114 (seq114.drop 10) = 716 := by
    have hdk : seq114.drop 10 = false :: true :: seq114.drop 12 := by decide
    have hd1 : seq114.drop 11 = true :: seq114.drop 12 := by decide
    have hc : dotSpin seq114 (seq114.drop 11) = (3) := lag_cert seq114 (seq114.drop 11) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_11]
    decide
  have h_9 : labsEnergyFrom seq114 (seq114.drop 9) = 716 := by
    have hdk : seq114.drop 9 = false :: false :: seq114.drop 11 := by decide
    have hd1 : seq114.drop 10 = false :: seq114.drop 11 := by decide
    have hc : dotSpin seq114 (seq114.drop 10) = (0) := lag_cert seq114 (seq114.drop 10) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_10]
    decide
  have h_8 : labsEnergyFrom seq114 (seq114.drop 8) = 741 := by
    have hdk : seq114.drop 8 = false :: false :: seq114.drop 10 := by decide
    have hd1 : seq114.drop 9 = false :: seq114.drop 10 := by decide
    have hc : dotSpin seq114 (seq114.drop 9) = (-5) := lag_cert seq114 (seq114.drop 9) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_9]
    decide
  have h_7 : labsEnergyFrom seq114 (seq114.drop 7) = 745 := by
    have hdk : seq114.drop 7 = false :: false :: seq114.drop 9 := by decide
    have hd1 : seq114.drop 8 = false :: seq114.drop 9 := by decide
    have hc : dotSpin seq114 (seq114.drop 8) = (-2) := lag_cert seq114 (seq114.drop 8) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_8]
    decide
  have h_6 : labsEnergyFrom seq114 (seq114.drop 6) = 746 := by
    have hdk : seq114.drop 6 = false :: false :: seq114.drop 8 := by decide
    have hd1 : seq114.drop 7 = false :: seq114.drop 8 := by decide
    have hc : dotSpin seq114 (seq114.drop 7) = (1) := lag_cert seq114 (seq114.drop 7) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_7]
    decide
  have h_5 : labsEnergyFrom seq114 (seq114.drop 5) = 750 := by
    have hdk : seq114.drop 5 = false :: false :: seq114.drop 7 := by decide
    have hd1 : seq114.drop 6 = false :: seq114.drop 7 := by decide
    have hc : dotSpin seq114 (seq114.drop 6) = (-2) := lag_cert seq114 (seq114.drop 6) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_6]
    decide
  have h_4 : labsEnergyFrom seq114 (seq114.drop 4) = 751 := by
    have hdk : seq114.drop 4 = true :: false :: seq114.drop 6 := by decide
    have hd1 : seq114.drop 5 = false :: seq114.drop 6 := by decide
    have hc : dotSpin seq114 (seq114.drop 5) = (-1) := lag_cert seq114 (seq114.drop 5) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_5]
    decide
  have h_3 : labsEnergyFrom seq114 (seq114.drop 3) = 755 := by
    have hdk : seq114.drop 3 = false :: true :: seq114.drop 5 := by decide
    have hd1 : seq114.drop 4 = true :: seq114.drop 5 := by decide
    have hc : dotSpin seq114 (seq114.drop 4) = (-2) := lag_cert seq114 (seq114.drop 4) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_4]
    decide
  have h_2 : labsEnergyFrom seq114 (seq114.drop 2) = 756 := by
    have hdk : seq114.drop 2 = true :: false :: seq114.drop 4 := by decide
    have hd1 : seq114.drop 3 = false :: seq114.drop 4 := by decide
    have hc : dotSpin seq114 (seq114.drop 3) = (1) := lag_cert seq114 (seq114.drop 3) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_3]
    decide
  have h_1 : labsEnergyFrom seq114 (seq114.drop 1) = 760 := by
    have hdk : seq114.drop 1 = true :: true :: seq114.drop 3 := by decide
    have hd1 : seq114.drop 2 = true :: seq114.drop 3 := by decide
    have hc : dotSpin seq114 (seq114.drop 2) = (-2) := lag_cert seq114 (seq114.drop 2) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_2]
    decide
  have h_0 : labsEnergyFrom seq114 (seq114.drop 0) = 761 := by
    have hdk : seq114.drop 0 = false :: true :: seq114.drop 2 := by decide
    have hd1 : seq114.drop 1 = true :: seq114.drop 2 := by decide
    have hc : dotSpin seq114 (seq114.drop 1) = (-1) := lag_cert seq114 (seq114.drop 1) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_1]
    decide
  exact h_0

theorem record_N114_verified :
    seq114.length = 114 ∧
    labsEnergy seq114 = 761 ∧
    labsEnergy seq114 < 777 ∧
    seq114.length * seq114.length * 1000 > 2 * labsEnergy seq114 * 8538 := by
  have hlen : seq114.length = 114 := by decide
  have he : labsEnergy seq114 = 761 := seq114_energy_eq
  exact ⟨hlen, he, by omega, by rw [hlen, he]; omega⟩

/-- Improved LABS sequence for N = 118 (E = 799 < BKV 807, hex = 03E0401BBA57189CCA9C3159534D34). -/
def seq118 : List Bool :=
  [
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

private theorem seq118_energy_eq : labsEnergy seq118 = 799 := by
  have h_117 : labsEnergyFrom seq118 (seq118.drop 117) = 0 := by decide
  have h_116 : labsEnergyFrom seq118 (seq118.drop 116) = 1 := by
    have hdk : seq118.drop 116 = false :: true :: seq118.drop 118 := by decide
    have hd1 : seq118.drop 117 = true :: seq118.drop 118 := by decide
    have hc : dotSpin seq118 (seq118.drop 117) = (-1) := lag_cert seq118 (seq118.drop 117) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_117]
    decide
  have h_115 : labsEnergyFrom seq118 (seq118.drop 115) = 1 := by
    have hdk : seq118.drop 115 = true :: false :: seq118.drop 117 := by decide
    have hd1 : seq118.drop 116 = false :: seq118.drop 117 := by decide
    have hc : dotSpin seq118 (seq118.drop 116) = (0) := lag_cert seq118 (seq118.drop 116) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_116]
    decide
  have h_114 : labsEnergyFrom seq118 (seq118.drop 114) = 2 := by
    have hdk : seq118.drop 114 = true :: true :: seq118.drop 116 := by decide
    have hd1 : seq118.drop 115 = true :: seq118.drop 116 := by decide
    have hc : dotSpin seq118 (seq118.drop 115) = (-1) := lag_cert seq118 (seq118.drop 115) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_115]
    decide
  have h_113 : labsEnergyFrom seq118 (seq118.drop 113) = 6 := by
    have hdk : seq118.drop 113 = false :: true :: seq118.drop 115 := by decide
    have hd1 : seq118.drop 114 = true :: seq118.drop 115 := by decide
    have hc : dotSpin seq118 (seq118.drop 114) = (-2) := lag_cert seq118 (seq118.drop 114) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_114]
    decide
  have h_112 : labsEnergyFrom seq118 (seq118.drop 112) = 7 := by
    have hdk : seq118.drop 112 = false :: false :: seq118.drop 114 := by decide
    have hd1 : seq118.drop 113 = false :: seq118.drop 114 := by decide
    have hc : dotSpin seq118 (seq118.drop 113) = (-1) := lag_cert seq118 (seq118.drop 113) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_113]
    decide
  have h_111 : labsEnergyFrom seq118 (seq118.drop 111) = 7 := by
    have hdk : seq118.drop 111 = true :: false :: seq118.drop 113 := by decide
    have hd1 : seq118.drop 112 = false :: seq118.drop 113 := by decide
    have hc : dotSpin seq118 (seq118.drop 112) = (0) := lag_cert seq118 (seq118.drop 112) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_112]
    decide
  have h_110 : labsEnergyFrom seq118 (seq118.drop 110) = 8 := by
    have hdk : seq118.drop 110 = false :: true :: seq118.drop 112 := by decide
    have hd1 : seq118.drop 111 = true :: seq118.drop 112 := by decide
    have hc : dotSpin seq118 (seq118.drop 111) = (1) := lag_cert seq118 (seq118.drop 111) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_111]
    decide
  have h_109 : labsEnergyFrom seq118 (seq118.drop 109) = 8 := by
    have hdk : seq118.drop 109 = true :: false :: seq118.drop 111 := by decide
    have hd1 : seq118.drop 110 = false :: seq118.drop 111 := by decide
    have hc : dotSpin seq118 (seq118.drop 110) = (0) := lag_cert seq118 (seq118.drop 110) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_110]
    decide
  have h_108 : labsEnergyFrom seq118 (seq118.drop 108) = 9 := by
    have hdk : seq118.drop 108 = true :: true :: seq118.drop 110 := by decide
    have hd1 : seq118.drop 109 = true :: seq118.drop 110 := by decide
    have hc : dotSpin seq118 (seq118.drop 109) = (1) := lag_cert seq118 (seq118.drop 109) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_109]
    decide
  have h_107 : labsEnergyFrom seq118 (seq118.drop 107) = 13 := by
    have hdk : seq118.drop 107 = false :: true :: seq118.drop 109 := by decide
    have hd1 : seq118.drop 108 = true :: seq118.drop 109 := by decide
    have hc : dotSpin seq118 (seq118.drop 108) = (2) := lag_cert seq118 (seq118.drop 108) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_108]
    decide
  have h_106 : labsEnergyFrom seq118 (seq118.drop 106) = 14 := by
    have hdk : seq118.drop 106 = false :: false :: seq118.drop 108 := by decide
    have hd1 : seq118.drop 107 = false :: seq118.drop 108 := by decide
    have hc : dotSpin seq118 (seq118.drop 107) = (1) := lag_cert seq118 (seq118.drop 107) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_107]
    decide
  have h_105 : labsEnergyFrom seq118 (seq118.drop 105) = 18 := by
    have hdk : seq118.drop 105 = true :: false :: seq118.drop 107 := by decide
    have hd1 : seq118.drop 106 = false :: seq118.drop 107 := by decide
    have hc : dotSpin seq118 (seq118.drop 106) = (-2) := lag_cert seq118 (seq118.drop 106) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_106]
    decide
  have h_104 : labsEnergyFrom seq118 (seq118.drop 104) = 19 := by
    have hdk : seq118.drop 104 = false :: true :: seq118.drop 106 := by decide
    have hd1 : seq118.drop 105 = true :: seq118.drop 106 := by decide
    have hc : dotSpin seq118 (seq118.drop 105) = (1) := lag_cert seq118 (seq118.drop 105) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_105]
    decide
  have h_103 : labsEnergyFrom seq118 (seq118.drop 103) = 23 := by
    have hdk : seq118.drop 103 = true :: false :: seq118.drop 105 := by decide
    have hd1 : seq118.drop 104 = false :: seq118.drop 105 := by decide
    have hc : dotSpin seq118 (seq118.drop 104) = (-2) := lag_cert seq118 (seq118.drop 104) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_104]
    decide
  have h_102 : labsEnergyFrom seq118 (seq118.drop 102) = 32 := by
    have hdk : seq118.drop 102 = true :: true :: seq118.drop 104 := by decide
    have hd1 : seq118.drop 103 = true :: seq118.drop 104 := by decide
    have hc : dotSpin seq118 (seq118.drop 103) = (-3) := lag_cert seq118 (seq118.drop 103) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_103]
    decide
  have h_101 : labsEnergyFrom seq118 (seq118.drop 101) = 32 := by
    have hdk : seq118.drop 101 = false :: true :: seq118.drop 103 := by decide
    have hd1 : seq118.drop 102 = true :: seq118.drop 103 := by decide
    have hc : dotSpin seq118 (seq118.drop 102) = (0) := lag_cert seq118 (seq118.drop 102) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_102]
    decide
  have h_100 : labsEnergyFrom seq118 (seq118.drop 100) = 33 := by
    have hdk : seq118.drop 100 = false :: false :: seq118.drop 102 := by decide
    have hd1 : seq118.drop 101 = false :: seq118.drop 102 := by decide
    have hc : dotSpin seq118 (seq118.drop 101) = (1) := lag_cert seq118 (seq118.drop 101) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_101]
    decide
  have h_99 : labsEnergyFrom seq118 (seq118.drop 99) = 33 := by
    have hdk : seq118.drop 99 = true :: false :: seq118.drop 101 := by decide
    have hd1 : seq118.drop 100 = false :: seq118.drop 101 := by decide
    have hc : dotSpin seq118 (seq118.drop 100) = (0) := lag_cert seq118 (seq118.drop 100) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_100]
    decide
  have h_98 : labsEnergyFrom seq118 (seq118.drop 98) = 34 := by
    have hdk : seq118.drop 98 = false :: true :: seq118.drop 100 := by decide
    have hd1 : seq118.drop 99 = true :: seq118.drop 100 := by decide
    have hc : dotSpin seq118 (seq118.drop 99) = (-1) := lag_cert seq118 (seq118.drop 99) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_99]
    decide
  have h_97 : labsEnergyFrom seq118 (seq118.drop 97) = 34 := by
    have hdk : seq118.drop 97 = true :: false :: seq118.drop 99 := by decide
    have hd1 : seq118.drop 98 = false :: seq118.drop 99 := by decide
    have hc : dotSpin seq118 (seq118.drop 98) = (0) := lag_cert seq118 (seq118.drop 98) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_98]
    decide
  have h_96 : labsEnergyFrom seq118 (seq118.drop 96) = 35 := by
    have hdk : seq118.drop 96 = false :: true :: seq118.drop 98 := by decide
    have hd1 : seq118.drop 97 = true :: seq118.drop 98 := by decide
    have hc : dotSpin seq118 (seq118.drop 97) = (-1) := lag_cert seq118 (seq118.drop 97) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_97]
    decide
  have h_95 : labsEnergyFrom seq118 (seq118.drop 95) = 35 := by
    have hdk : seq118.drop 95 = true :: false :: seq118.drop 97 := by decide
    have hd1 : seq118.drop 96 = false :: seq118.drop 97 := by decide
    have hc : dotSpin seq118 (seq118.drop 96) = (0) := lag_cert seq118 (seq118.drop 96) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_96]
    decide
  have h_94 : labsEnergyFrom seq118 (seq118.drop 94) = 36 := by
    have hdk : seq118.drop 94 = false :: true :: seq118.drop 96 := by decide
    have hd1 : seq118.drop 95 = true :: seq118.drop 96 := by decide
    have hc : dotSpin seq118 (seq118.drop 95) = (-1) := lag_cert seq118 (seq118.drop 95) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_95]
    decide
  have h_93 : labsEnergyFrom seq118 (seq118.drop 93) = 36 := by
    have hdk : seq118.drop 93 = false :: false :: seq118.drop 95 := by decide
    have hd1 : seq118.drop 94 = false :: seq118.drop 95 := by decide
    have hc : dotSpin seq118 (seq118.drop 94) = (0) := lag_cert seq118 (seq118.drop 94) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_94]
    decide
  have h_92 : labsEnergyFrom seq118 (seq118.drop 92) = 37 := by
    have hdk : seq118.drop 92 = true :: false :: seq118.drop 94 := by decide
    have hd1 : seq118.drop 93 = false :: seq118.drop 94 := by decide
    have hc : dotSpin seq118 (seq118.drop 93) = (1) := lag_cert seq118 (seq118.drop 93) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_93]
    decide
  have h_91 : labsEnergyFrom seq118 (seq118.drop 91) = 37 := by
    have hdk : seq118.drop 91 = true :: true :: seq118.drop 93 := by decide
    have hd1 : seq118.drop 92 = true :: seq118.drop 93 := by decide
    have hc : dotSpin seq118 (seq118.drop 92) = (0) := lag_cert seq118 (seq118.drop 92) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_92]
    decide
  have h_90 : labsEnergyFrom seq118 (seq118.drop 90) = 38 := by
    have hdk : seq118.drop 90 = false :: true :: seq118.drop 92 := by decide
    have hd1 : seq118.drop 91 = true :: seq118.drop 92 := by decide
    have hc : dotSpin seq118 (seq118.drop 91) = (-1) := lag_cert seq118 (seq118.drop 91) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_91]
    decide
  have h_89 : labsEnergyFrom seq118 (seq118.drop 89) = 42 := by
    have hdk : seq118.drop 89 = true :: false :: seq118.drop 91 := by decide
    have hd1 : seq118.drop 90 = false :: seq118.drop 91 := by decide
    have hc : dotSpin seq118 (seq118.drop 90) = (-2) := lag_cert seq118 (seq118.drop 90) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_90]
    decide
  have h_88 : labsEnergyFrom seq118 (seq118.drop 88) = 43 := by
    have hdk : seq118.drop 88 = false :: true :: seq118.drop 90 := by decide
    have hd1 : seq118.drop 89 = true :: seq118.drop 90 := by decide
    have hc : dotSpin seq118 (seq118.drop 89) = (-1) := lag_cert seq118 (seq118.drop 89) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_89]
    decide
  have h_87 : labsEnergyFrom seq118 (seq118.drop 87) = 43 := by
    have hdk : seq118.drop 87 = true :: false :: seq118.drop 89 := by decide
    have hd1 : seq118.drop 88 = false :: seq118.drop 89 := by decide
    have hc : dotSpin seq118 (seq118.drop 88) = (0) := lag_cert seq118 (seq118.drop 88) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_88]
    decide
  have h_86 : labsEnergyFrom seq118 (seq118.drop 86) = 44 := by
    have hdk : seq118.drop 86 = false :: true :: seq118.drop 88 := by decide
    have hd1 : seq118.drop 87 = true :: seq118.drop 88 := by decide
    have hc : dotSpin seq118 (seq118.drop 87) = (1) := lag_cert seq118 (seq118.drop 87) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_87]
    decide
  have h_85 : labsEnergyFrom seq118 (seq118.drop 85) = 44 := by
    have hdk : seq118.drop 85 = false :: false :: seq118.drop 87 := by decide
    have hd1 : seq118.drop 86 = false :: seq118.drop 87 := by decide
    have hc : dotSpin seq118 (seq118.drop 86) = (0) := lag_cert seq118 (seq118.drop 86) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_86]
    decide
  have h_84 : labsEnergyFrom seq118 (seq118.drop 84) = 53 := by
    have hdk : seq118.drop 84 = false :: false :: seq118.drop 86 := by decide
    have hd1 : seq118.drop 85 = false :: seq118.drop 86 := by decide
    have hc : dotSpin seq118 (seq118.drop 85) = (3) := lag_cert seq118 (seq118.drop 85) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_85]
    decide
  have h_83 : labsEnergyFrom seq118 (seq118.drop 83) = 53 := by
    have hdk : seq118.drop 83 = true :: false :: seq118.drop 85 := by decide
    have hd1 : seq118.drop 84 = false :: seq118.drop 85 := by decide
    have hc : dotSpin seq118 (seq118.drop 84) = (0) := lag_cert seq118 (seq118.drop 84) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_84]
    decide
  have h_82 : labsEnergyFrom seq118 (seq118.drop 82) = 78 := by
    have hdk : seq118.drop 82 = true :: true :: seq118.drop 84 := by decide
    have hd1 : seq118.drop 83 = true :: seq118.drop 84 := by decide
    have hc : dotSpin seq118 (seq118.drop 83) = (5) := lag_cert seq118 (seq118.drop 83) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_83]
    decide
  have h_81 : labsEnergyFrom seq118 (seq118.drop 81) = 82 := by
    have hdk : seq118.drop 81 = false :: true :: seq118.drop 83 := by decide
    have hd1 : seq118.drop 82 = true :: seq118.drop 83 := by decide
    have hc : dotSpin seq118 (seq118.drop 82) = (2) := lag_cert seq118 (seq118.drop 82) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_82]
    decide
  have h_80 : labsEnergyFrom seq118 (seq118.drop 80) = 107 := by
    have hdk : seq118.drop 80 = false :: false :: seq118.drop 82 := by decide
    have hd1 : seq118.drop 81 = false :: seq118.drop 82 := by decide
    have hc : dotSpin seq118 (seq118.drop 81) = (5) := lag_cert seq118 (seq118.drop 81) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_81]
    decide
  have h_79 : labsEnergyFrom seq118 (seq118.drop 79) = 111 := by
    have hdk : seq118.drop 79 = false :: false :: seq118.drop 81 := by decide
    have hd1 : seq118.drop 80 = false :: seq118.drop 81 := by decide
    have hc : dotSpin seq118 (seq118.drop 80) = (2) := lag_cert seq118 (seq118.drop 80) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_80]
    decide
  have h_78 : labsEnergyFrom seq118 (seq118.drop 78) = 112 := by
    have hdk : seq118.drop 78 = false :: false :: seq118.drop 80 := by decide
    have hd1 : seq118.drop 79 = false :: seq118.drop 80 := by decide
    have hc : dotSpin seq118 (seq118.drop 79) = (1) := lag_cert seq118 (seq118.drop 79) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_79]
    decide
  have h_77 : labsEnergyFrom seq118 (seq118.drop 77) = 116 := by
    have hdk : seq118.drop 77 = true :: false :: seq118.drop 79 := by decide
    have hd1 : seq118.drop 78 = false :: seq118.drop 79 := by decide
    have hc : dotSpin seq118 (seq118.drop 78) = (-2) := lag_cert seq118 (seq118.drop 78) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_78]
    decide
  have h_76 : labsEnergyFrom seq118 (seq118.drop 76) = 117 := by
    have hdk : seq118.drop 76 = true :: true :: seq118.drop 78 := by decide
    have hd1 : seq118.drop 77 = true :: seq118.drop 78 := by decide
    have hc : dotSpin seq118 (seq118.drop 77) = (1) := lag_cert seq118 (seq118.drop 77) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_77]
    decide
  have h_75 : labsEnergyFrom seq118 (seq118.drop 75) = 121 := by
    have hdk : seq118.drop 75 = true :: true :: seq118.drop 77 := by decide
    have hd1 : seq118.drop 76 = true :: seq118.drop 77 := by decide
    have hc : dotSpin seq118 (seq118.drop 76) = (-2) := lag_cert seq118 (seq118.drop 76) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_76]
    decide
  have h_74 : labsEnergyFrom seq118 (seq118.drop 74) = 122 := by
    have hdk : seq118.drop 74 = false :: true :: seq118.drop 76 := by decide
    have hd1 : seq118.drop 75 = true :: seq118.drop 76 := by decide
    have hc : dotSpin seq118 (seq118.drop 75) = (1) := lag_cert seq118 (seq118.drop 75) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_75]
    decide
  have h_73 : labsEnergyFrom seq118 (seq118.drop 73) = 138 := by
    have hdk : seq118.drop 73 = false :: false :: seq118.drop 75 := by decide
    have hd1 : seq118.drop 74 = false :: seq118.drop 75 := by decide
    have hc : dotSpin seq118 (seq118.drop 74) = (4) := lag_cert seq118 (seq118.drop 74) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_74]
    decide
  have h_72 : labsEnergyFrom seq118 (seq118.drop 72) = 139 := by
    have hdk : seq118.drop 72 = true :: false :: seq118.drop 74 := by decide
    have hd1 : seq118.drop 73 = false :: seq118.drop 74 := by decide
    have hc : dotSpin seq118 (seq118.drop 73) = (1) := lag_cert seq118 (seq118.drop 73) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_73]
    decide
  have h_71 : labsEnergyFrom seq118 (seq118.drop 71) = 143 := by
    have hdk : seq118.drop 71 = false :: true :: seq118.drop 73 := by decide
    have hd1 : seq118.drop 72 = true :: seq118.drop 73 := by decide
    have hc : dotSpin seq118 (seq118.drop 72) = (-2) := lag_cert seq118 (seq118.drop 72) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_72]
    decide
  have h_70 : labsEnergyFrom seq118 (seq118.drop 70) = 152 := by
    have hdk : seq118.drop 70 = true :: false :: seq118.drop 72 := by decide
    have hd1 : seq118.drop 71 = false :: seq118.drop 72 := by decide
    have hc : dotSpin seq118 (seq118.drop 71) = (-3) := lag_cert seq118 (seq118.drop 71) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_71]
    decide
  have h_69 : labsEnergyFrom seq118 (seq118.drop 69) = 156 := by
    have hdk : seq118.drop 69 = false :: true :: seq118.drop 71 := by decide
    have hd1 : seq118.drop 70 = true :: seq118.drop 71 := by decide
    have hc : dotSpin seq118 (seq118.drop 70) = (2) := lag_cert seq118 (seq118.drop 70) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_70]
    decide
  have h_68 : labsEnergyFrom seq118 (seq118.drop 68) = 157 := by
    have hdk : seq118.drop 68 = true :: false :: seq118.drop 70 := by decide
    have hd1 : seq118.drop 69 = false :: seq118.drop 70 := by decide
    have hc : dotSpin seq118 (seq118.drop 69) = (-1) := lag_cert seq118 (seq118.drop 69) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_69]
    decide
  have h_67 : labsEnergyFrom seq118 (seq118.drop 67) = 193 := by
    have hdk : seq118.drop 67 = false :: true :: seq118.drop 69 := by decide
    have hd1 : seq118.drop 68 = true :: seq118.drop 69 := by decide
    have hc : dotSpin seq118 (seq118.drop 68) = (6) := lag_cert seq118 (seq118.drop 68) (6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_68]
    decide
  have h_66 : labsEnergyFrom seq118 (seq118.drop 66) = 242 := by
    have hdk : seq118.drop 66 = false :: false :: seq118.drop 68 := by decide
    have hd1 : seq118.drop 67 = false :: seq118.drop 68 := by decide
    have hc : dotSpin seq118 (seq118.drop 67) = (7) := lag_cert seq118 (seq118.drop 67) (7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_67]
    decide
  have h_65 : labsEnergyFrom seq118 (seq118.drop 65) = 246 := by
    have hdk : seq118.drop 65 = true :: false :: seq118.drop 67 := by decide
    have hd1 : seq118.drop 66 = false :: seq118.drop 67 := by decide
    have hc : dotSpin seq118 (seq118.drop 66) = (-2) := lag_cert seq118 (seq118.drop 66) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_66]
    decide
  have h_64 : labsEnergyFrom seq118 (seq118.drop 64) = 255 := by
    have hdk : seq118.drop 64 = true :: true :: seq118.drop 66 := by decide
    have hd1 : seq118.drop 65 = true :: seq118.drop 66 := by decide
    have hc : dotSpin seq118 (seq118.drop 65) = (3) := lag_cert seq118 (seq118.drop 65) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_65]
    decide
  have h_63 : labsEnergyFrom seq118 (seq118.drop 63) = 259 := by
    have hdk : seq118.drop 63 = false :: true :: seq118.drop 65 := by decide
    have hd1 : seq118.drop 64 = true :: seq118.drop 65 := by decide
    have hc : dotSpin seq118 (seq118.drop 64) = (2) := lag_cert seq118 (seq118.drop 64) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_64]
    decide
  have h_62 : labsEnergyFrom seq118 (seq118.drop 62) = 260 := by
    have hdk : seq118.drop 62 = false :: false :: seq118.drop 64 := by decide
    have hd1 : seq118.drop 63 = false :: seq118.drop 64 := by decide
    have hc : dotSpin seq118 (seq118.drop 63) = (-1) := lag_cert seq118 (seq118.drop 63) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_63]
    decide
  have h_61 : labsEnergyFrom seq118 (seq118.drop 61) = 276 := by
    have hdk : seq118.drop 61 = true :: false :: seq118.drop 63 := by decide
    have hd1 : seq118.drop 62 = false :: seq118.drop 63 := by decide
    have hc : dotSpin seq118 (seq118.drop 62) = (4) := lag_cert seq118 (seq118.drop 62) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_62]
    decide
  have h_60 : labsEnergyFrom seq118 (seq118.drop 60) = 277 := by
    have hdk : seq118.drop 60 = true :: true :: seq118.drop 62 := by decide
    have hd1 : seq118.drop 61 = true :: seq118.drop 62 := by decide
    have hc : dotSpin seq118 (seq118.drop 61) = (1) := lag_cert seq118 (seq118.drop 61) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_61]
    decide
  have h_59 : labsEnergyFrom seq118 (seq118.drop 59) = 293 := by
    have hdk : seq118.drop 59 = true :: true :: seq118.drop 61 := by decide
    have hd1 : seq118.drop 60 = true :: seq118.drop 61 := by decide
    have hc : dotSpin seq118 (seq118.drop 60) = (-4) := lag_cert seq118 (seq118.drop 60) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_60]
    decide
  have h_58 : labsEnergyFrom seq118 (seq118.drop 58) = 302 := by
    have hdk : seq118.drop 58 = false :: true :: seq118.drop 60 := by decide
    have hd1 : seq118.drop 59 = true :: seq118.drop 60 := by decide
    have hc : dotSpin seq118 (seq118.drop 59) = (3) := lag_cert seq118 (seq118.drop 59) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_59]
    decide
  have h_57 : labsEnergyFrom seq118 (seq118.drop 57) = 306 := by
    have hdk : seq118.drop 57 = false :: false :: seq118.drop 59 := by decide
    have hd1 : seq118.drop 58 = false :: seq118.drop 59 := by decide
    have hc : dotSpin seq118 (seq118.drop 58) = (2) := lag_cert seq118 (seq118.drop 58) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_58]
    decide
  have h_56 : labsEnergyFrom seq118 (seq118.drop 56) = 307 := by
    have hdk : seq118.drop 56 = true :: false :: seq118.drop 58 := by decide
    have hd1 : seq118.drop 57 = false :: seq118.drop 58 := by decide
    have hc : dotSpin seq118 (seq118.drop 57) = (1) := lag_cert seq118 (seq118.drop 57) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_57]
    decide
  have h_55 : labsEnergyFrom seq118 (seq118.drop 55) = 311 := by
    have hdk : seq118.drop 55 = false :: true :: seq118.drop 57 := by decide
    have hd1 : seq118.drop 56 = true :: seq118.drop 57 := by decide
    have hc : dotSpin seq118 (seq118.drop 56) = (2) := lag_cert seq118 (seq118.drop 56) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_56]
    decide
  have h_54 : labsEnergyFrom seq118 (seq118.drop 54) = 320 := by
    have hdk : seq118.drop 54 = false :: false :: seq118.drop 56 := by decide
    have hd1 : seq118.drop 55 = false :: seq118.drop 56 := by decide
    have hc : dotSpin seq118 (seq118.drop 55) = (3) := lag_cert seq118 (seq118.drop 55) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_55]
    decide
  have h_53 : labsEnergyFrom seq118 (seq118.drop 53) = 320 := by
    have hdk : seq118.drop 53 = false :: false :: seq118.drop 55 := by decide
    have hd1 : seq118.drop 54 = false :: seq118.drop 55 := by decide
    have hc : dotSpin seq118 (seq118.drop 54) = (0) := lag_cert seq118 (seq118.drop 54) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_54]
    decide
  have h_52 : labsEnergyFrom seq118 (seq118.drop 52) = 329 := by
    have hdk : seq118.drop 52 = true :: false :: seq118.drop 54 := by decide
    have hd1 : seq118.drop 53 = false :: seq118.drop 54 := by decide
    have hc : dotSpin seq118 (seq118.drop 53) = (3) := lag_cert seq118 (seq118.drop 53) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_53]
    decide
  have h_51 : labsEnergyFrom seq118 (seq118.drop 51) = 329 := by
    have hdk : seq118.drop 51 = true :: true :: seq118.drop 53 := by decide
    have hd1 : seq118.drop 52 = true :: seq118.drop 53 := by decide
    have hc : dotSpin seq118 (seq118.drop 52) = (0) := lag_cert seq118 (seq118.drop 52) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_52]
    decide
  have h_50 : labsEnergyFrom seq118 (seq118.drop 50) = 338 := by
    have hdk : seq118.drop 50 = false :: true :: seq118.drop 52 := by decide
    have hd1 : seq118.drop 51 = true :: seq118.drop 52 := by decide
    have hc : dotSpin seq118 (seq118.drop 51) = (3) := lag_cert seq118 (seq118.drop 51) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_51]
    decide
  have h_49 : labsEnergyFrom seq118 (seq118.drop 49) = 338 := by
    have hdk : seq118.drop 49 = false :: false :: seq118.drop 51 := by decide
    have hd1 : seq118.drop 50 = false :: seq118.drop 51 := by decide
    have hc : dotSpin seq118 (seq118.drop 50) = (0) := lag_cert seq118 (seq118.drop 50) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_50]
    decide
  have h_48 : labsEnergyFrom seq118 (seq118.drop 48) = 339 := by
    have hdk : seq118.drop 48 = false :: false :: seq118.drop 50 := by decide
    have hd1 : seq118.drop 49 = false :: seq118.drop 50 := by decide
    have hc : dotSpin seq118 (seq118.drop 49) = (-1) := lag_cert seq118 (seq118.drop 49) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_49]
    decide
  have h_47 : labsEnergyFrom seq118 (seq118.drop 47) = 355 := by
    have hdk : seq118.drop 47 = true :: false :: seq118.drop 49 := by decide
    have hd1 : seq118.drop 48 = false :: seq118.drop 49 := by decide
    have hc : dotSpin seq118 (seq118.drop 48) = (-4) := lag_cert seq118 (seq118.drop 48) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_48]
    decide
  have h_46 : labsEnergyFrom seq118 (seq118.drop 46) = 364 := by
    have hdk : seq118.drop 46 = true :: true :: seq118.drop 48 := by decide
    have hd1 : seq118.drop 47 = true :: seq118.drop 48 := by decide
    have hc : dotSpin seq118 (seq118.drop 47) = (-3) := lag_cert seq118 (seq118.drop 47) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_47]
    decide
  have h_45 : labsEnergyFrom seq118 (seq118.drop 45) = 364 := by
    have hdk : seq118.drop 45 = true :: true :: seq118.drop 47 := by decide
    have hd1 : seq118.drop 46 = true :: seq118.drop 47 := by decide
    have hc : dotSpin seq118 (seq118.drop 46) = (0) := lag_cert seq118 (seq118.drop 46) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_46]
    decide
  have h_44 : labsEnergyFrom seq118 (seq118.drop 44) = 373 := by
    have hdk : seq118.drop 44 = false :: true :: seq118.drop 46 := by decide
    have hd1 : seq118.drop 45 = true :: seq118.drop 46 := by decide
    have hc : dotSpin seq118 (seq118.drop 45) = (-3) := lag_cert seq118 (seq118.drop 45) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_45]
    decide
  have h_43 : labsEnergyFrom seq118 (seq118.drop 43) = 409 := by
    have hdk : seq118.drop 43 = true :: false :: seq118.drop 45 := by decide
    have hd1 : seq118.drop 44 = false :: seq118.drop 45 := by decide
    have hc : dotSpin seq118 (seq118.drop 44) = (6) := lag_cert seq118 (seq118.drop 44) (6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_44]
    decide
  have h_42 : labsEnergyFrom seq118 (seq118.drop 42) = 418 := by
    have hdk : seq118.drop 42 = false :: true :: seq118.drop 44 := by decide
    have hd1 : seq118.drop 43 = true :: seq118.drop 44 := by decide
    have hc : dotSpin seq118 (seq118.drop 43) = (-3) := lag_cert seq118 (seq118.drop 43) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_43]
    decide
  have h_41 : labsEnergyFrom seq118 (seq118.drop 41) = 434 := by
    have hdk : seq118.drop 41 = true :: false :: seq118.drop 43 := by decide
    have hd1 : seq118.drop 42 = false :: seq118.drop 43 := by decide
    have hc : dotSpin seq118 (seq118.drop 42) = (-4) := lag_cert seq118 (seq118.drop 42) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_42]
    decide
  have h_40 : labsEnergyFrom seq118 (seq118.drop 40) = 435 := by
    have hdk : seq118.drop 40 = false :: true :: seq118.drop 42 := by decide
    have hd1 : seq118.drop 41 = true :: seq118.drop 42 := by decide
    have hc : dotSpin seq118 (seq118.drop 41) = (1) := lag_cert seq118 (seq118.drop 41) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_41]
    decide
  have h_39 : labsEnergyFrom seq118 (seq118.drop 39) = 435 := by
    have hdk : seq118.drop 39 = false :: false :: seq118.drop 41 := by decide
    have hd1 : seq118.drop 40 = false :: seq118.drop 41 := by decide
    have hc : dotSpin seq118 (seq118.drop 40) = (0) := lag_cert seq118 (seq118.drop 40) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_40]
    decide
  have h_38 : labsEnergyFrom seq118 (seq118.drop 38) = 436 := by
    have hdk : seq118.drop 38 = true :: false :: seq118.drop 40 := by decide
    have hd1 : seq118.drop 39 = false :: seq118.drop 40 := by decide
    have hc : dotSpin seq118 (seq118.drop 39) = (1) := lag_cert seq118 (seq118.drop 39) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_39]
    decide
  have h_37 : labsEnergyFrom seq118 (seq118.drop 37) = 452 := by
    have hdk : seq118.drop 37 = false :: true :: seq118.drop 39 := by decide
    have hd1 : seq118.drop 38 = true :: seq118.drop 39 := by decide
    have hc : dotSpin seq118 (seq118.drop 38) = (4) := lag_cert seq118 (seq118.drop 38) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_38]
    decide
  have h_36 : labsEnergyFrom seq118 (seq118.drop 36) = 477 := by
    have hdk : seq118.drop 36 = true :: false :: seq118.drop 38 := by decide
    have hd1 : seq118.drop 37 = false :: seq118.drop 38 := by decide
    have hc : dotSpin seq118 (seq118.drop 37) = (5) := lag_cert seq118 (seq118.drop 37) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_37]
    decide
  have h_35 : labsEnergyFrom seq118 (seq118.drop 35) = 477 := by
    have hdk : seq118.drop 35 = true :: true :: seq118.drop 37 := by decide
    have hd1 : seq118.drop 36 = true :: seq118.drop 37 := by decide
    have hc : dotSpin seq118 (seq118.drop 36) = (0) := lag_cert seq118 (seq118.drop 36) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_36]
    decide
  have h_34 : labsEnergyFrom seq118 (seq118.drop 34) = 486 := by
    have hdk : seq118.drop 34 = true :: true :: seq118.drop 36 := by decide
    have hd1 : seq118.drop 35 = true :: seq118.drop 36 := by decide
    have hc : dotSpin seq118 (seq118.drop 35) = (-3) := lag_cert seq118 (seq118.drop 35) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_35]
    decide
  have h_33 : labsEnergyFrom seq118 (seq118.drop 33) = 490 := by
    have hdk : seq118.drop 33 = false :: true :: seq118.drop 35 := by decide
    have hd1 : seq118.drop 34 = true :: seq118.drop 35 := by decide
    have hc : dotSpin seq118 (seq118.drop 34) = (-2) := lag_cert seq118 (seq118.drop 34) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_34]
    decide
  have h_32 : labsEnergyFrom seq118 (seq118.drop 32) = 515 := by
    have hdk : seq118.drop 32 = true :: false :: seq118.drop 34 := by decide
    have hd1 : seq118.drop 33 = false :: seq118.drop 34 := by decide
    have hc : dotSpin seq118 (seq118.drop 33) = (-5) := lag_cert seq118 (seq118.drop 33) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_33]
    decide
  have h_31 : labsEnergyFrom seq118 (seq118.drop 31) = 519 := by
    have hdk : seq118.drop 31 = true :: true :: seq118.drop 33 := by decide
    have hd1 : seq118.drop 32 = true :: seq118.drop 33 := by decide
    have hc : dotSpin seq118 (seq118.drop 32) = (2) := lag_cert seq118 (seq118.drop 32) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_32]
    decide
  have h_30 : labsEnergyFrom seq118 (seq118.drop 30) = 520 := by
    have hdk : seq118.drop 30 = true :: true :: seq118.drop 32 := by decide
    have hd1 : seq118.drop 31 = true :: seq118.drop 32 := by decide
    have hc : dotSpin seq118 (seq118.drop 31) = (1) := lag_cert seq118 (seq118.drop 31) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_31]
    decide
  have h_29 : labsEnergyFrom seq118 (seq118.drop 29) = 524 := by
    have hdk : seq118.drop 29 = false :: true :: seq118.drop 31 := by decide
    have hd1 : seq118.drop 30 = true :: seq118.drop 31 := by decide
    have hc : dotSpin seq118 (seq118.drop 30) = (-2) := lag_cert seq118 (seq118.drop 30) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_30]
    decide
  have h_28 : labsEnergyFrom seq118 (seq118.drop 28) = 533 := by
    have hdk : seq118.drop 28 = true :: false :: seq118.drop 30 := by decide
    have hd1 : seq118.drop 29 = false :: seq118.drop 30 := by decide
    have hc : dotSpin seq118 (seq118.drop 29) = (3) := lag_cert seq118 (seq118.drop 29) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_29]
    decide
  have h_27 : labsEnergyFrom seq118 (seq118.drop 27) = 549 := by
    have hdk : seq118.drop 27 = true :: true :: seq118.drop 29 := by decide
    have hd1 : seq118.drop 28 = true :: seq118.drop 29 := by decide
    have hc : dotSpin seq118 (seq118.drop 28) = (-4) := lag_cert seq118 (seq118.drop 28) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_28]
    decide
  have h_26 : labsEnergyFrom seq118 (seq118.drop 26) = 558 := by
    have hdk : seq118.drop 26 = false :: true :: seq118.drop 28 := by decide
    have hd1 : seq118.drop 27 = true :: seq118.drop 28 := by decide
    have hc : dotSpin seq118 (seq118.drop 27) = (3) := lag_cert seq118 (seq118.drop 27) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_27]
    decide
  have h_25 : labsEnergyFrom seq118 (seq118.drop 25) = 562 := by
    have hdk : seq118.drop 25 = false :: false :: seq118.drop 27 := by decide
    have hd1 : seq118.drop 26 = false :: seq118.drop 27 := by decide
    have hc : dotSpin seq118 (seq118.drop 26) = (2) := lag_cert seq118 (seq118.drop 26) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_26]
    decide
  have h_24 : labsEnergyFrom seq118 (seq118.drop 24) = 587 := by
    have hdk : seq118.drop 24 = false :: false :: seq118.drop 26 := by decide
    have hd1 : seq118.drop 25 = false :: seq118.drop 26 := by decide
    have hc : dotSpin seq118 (seq118.drop 25) = (5) := lag_cert seq118 (seq118.drop 25) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_25]
    decide
  have h_23 : labsEnergyFrom seq118 (seq118.drop 23) = 591 := by
    have hdk : seq118.drop 23 = false :: false :: seq118.drop 25 := by decide
    have hd1 : seq118.drop 24 = false :: seq118.drop 25 := by decide
    have hc : dotSpin seq118 (seq118.drop 24) = (2) := lag_cert seq118 (seq118.drop 24) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_24]
    decide
  have h_22 : labsEnergyFrom seq118 (seq118.drop 22) = 592 := by
    have hdk : seq118.drop 22 = false :: false :: seq118.drop 24 := by decide
    have hd1 : seq118.drop 23 = false :: seq118.drop 24 := by decide
    have hc : dotSpin seq118 (seq118.drop 23) = (-1) := lag_cert seq118 (seq118.drop 23) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_23]
    decide
  have h_21 : labsEnergyFrom seq118 (seq118.drop 21) = 596 := by
    have hdk : seq118.drop 21 = false :: false :: seq118.drop 23 := by decide
    have hd1 : seq118.drop 22 = false :: seq118.drop 23 := by decide
    have hc : dotSpin seq118 (seq118.drop 22) = (2) := lag_cert seq118 (seq118.drop 22) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_22]
    decide
  have h_20 : labsEnergyFrom seq118 (seq118.drop 20) = 597 := by
    have hdk : seq118.drop 20 = false :: false :: seq118.drop 22 := by decide
    have hd1 : seq118.drop 21 = false :: seq118.drop 22 := by decide
    have hc : dotSpin seq118 (seq118.drop 21) = (-1) := lag_cert seq118 (seq118.drop 21) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_21]
    decide
  have h_19 : labsEnergyFrom seq118 (seq118.drop 19) = 601 := by
    have hdk : seq118.drop 19 = false :: false :: seq118.drop 21 := by decide
    have hd1 : seq118.drop 20 = false :: seq118.drop 21 := by decide
    have hc : dotSpin seq118 (seq118.drop 20) = (2) := lag_cert seq118 (seq118.drop 20) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_20]
    decide
  have h_18 : labsEnergyFrom seq118 (seq118.drop 18) = 610 := by
    have hdk : seq118.drop 18 = false :: false :: seq118.drop 20 := by decide
    have hd1 : seq118.drop 19 = false :: seq118.drop 20 := by decide
    have hc : dotSpin seq118 (seq118.drop 19) = (3) := lag_cert seq118 (seq118.drop 19) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_19]
    decide
  have h_17 : labsEnergyFrom seq118 (seq118.drop 17) = 614 := by
    have hdk : seq118.drop 17 = true :: false :: seq118.drop 19 := by decide
    have hd1 : seq118.drop 18 = false :: seq118.drop 19 := by decide
    have hc : dotSpin seq118 (seq118.drop 18) = (2) := lag_cert seq118 (seq118.drop 18) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_18]
    decide
  have h_16 : labsEnergyFrom seq118 (seq118.drop 16) = 623 := by
    have hdk : seq118.drop 16 = false :: true :: seq118.drop 18 := by decide
    have hd1 : seq118.drop 17 = true :: seq118.drop 18 := by decide
    have hc : dotSpin seq118 (seq118.drop 17) = (-3) := lag_cert seq118 (seq118.drop 17) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_17]
    decide
  have h_15 : labsEnergyFrom seq118 (seq118.drop 15) = 627 := by
    have hdk : seq118.drop 15 = false :: false :: seq118.drop 17 := by decide
    have hd1 : seq118.drop 16 = false :: seq118.drop 17 := by decide
    have hc : dotSpin seq118 (seq118.drop 16) = (2) := lag_cert seq118 (seq118.drop 16) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_16]
    decide
  have h_14 : labsEnergyFrom seq118 (seq118.drop 14) = 636 := by
    have hdk : seq118.drop 14 = false :: false :: seq118.drop 16 := by decide
    have hd1 : seq118.drop 15 = false :: seq118.drop 16 := by decide
    have hc : dotSpin seq118 (seq118.drop 15) = (-3) := lag_cert seq118 (seq118.drop 15) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_15]
    decide
  have h_13 : labsEnergyFrom seq118 (seq118.drop 13) = 636 := by
    have hdk : seq118.drop 13 = false :: false :: seq118.drop 15 := by decide
    have hd1 : seq118.drop 14 = false :: seq118.drop 15 := by decide
    have hc : dotSpin seq118 (seq118.drop 14) = (0) := lag_cert seq118 (seq118.drop 14) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_14]
    decide
  have h_12 : labsEnergyFrom seq118 (seq118.drop 12) = 637 := by
    have hdk : seq118.drop 12 = false :: false :: seq118.drop 14 := by decide
    have hd1 : seq118.drop 13 = false :: seq118.drop 14 := by decide
    have hc : dotSpin seq118 (seq118.drop 13) = (1) := lag_cert seq118 (seq118.drop 13) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_13]
    decide
  have h_11 : labsEnergyFrom seq118 (seq118.drop 11) = 637 := by
    have hdk : seq118.drop 11 = false :: false :: seq118.drop 13 := by decide
    have hd1 : seq118.drop 12 = false :: seq118.drop 13 := by decide
    have hc : dotSpin seq118 (seq118.drop 12) = (0) := lag_cert seq118 (seq118.drop 12) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_12]
    decide
  have h_10 : labsEnergyFrom seq118 (seq118.drop 10) = 638 := by
    have hdk : seq118.drop 10 = true :: false :: seq118.drop 12 := by decide
    have hd1 : seq118.drop 11 = false :: seq118.drop 12 := by decide
    have hc : dotSpin seq118 (seq118.drop 11) = (1) := lag_cert seq118 (seq118.drop 11) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_11]
    decide
  have h_9 : labsEnergyFrom seq118 (seq118.drop 9) = 638 := by
    have hdk : seq118.drop 9 = true :: true :: seq118.drop 11 := by decide
    have hd1 : seq118.drop 10 = true :: seq118.drop 11 := by decide
    have hc : dotSpin seq118 (seq118.drop 10) = (0) := lag_cert seq118 (seq118.drop 10) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_10]
    decide
  have h_8 : labsEnergyFrom seq118 (seq118.drop 8) = 647 := by
    have hdk : seq118.drop 8 = true :: true :: seq118.drop 10 := by decide
    have hd1 : seq118.drop 9 = true :: seq118.drop 10 := by decide
    have hc : dotSpin seq118 (seq118.drop 9) = (-3) := lag_cert seq118 (seq118.drop 9) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_9]
    decide
  have h_7 : labsEnergyFrom seq118 (seq118.drop 7) = 651 := by
    have hdk : seq118.drop 7 = true :: true :: seq118.drop 9 := by decide
    have hd1 : seq118.drop 8 = true :: seq118.drop 9 := by decide
    have hc : dotSpin seq118 (seq118.drop 8) = (2) := lag_cert seq118 (seq118.drop 8) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_8]
    decide
  have h_6 : labsEnergyFrom seq118 (seq118.drop 6) = 700 := by
    have hdk : seq118.drop 6 = true :: true :: seq118.drop 8 := by decide
    have hd1 : seq118.drop 7 = true :: seq118.drop 8 := by decide
    have hc : dotSpin seq118 (seq118.drop 7) = (-7) := lag_cert seq118 (seq118.drop 7) (-7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_7]
    decide
  have h_5 : labsEnergyFrom seq118 (seq118.drop 5) = 704 := by
    have hdk : seq118.drop 5 = false :: true :: seq118.drop 7 := by decide
    have hd1 : seq118.drop 6 = true :: seq118.drop 7 := by decide
    have hc : dotSpin seq118 (seq118.drop 6) = (2) := lag_cert seq118 (seq118.drop 6) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_6]
    decide
  have h_4 : labsEnergyFrom seq118 (seq118.drop 4) = 705 := by
    have hdk : seq118.drop 4 = false :: false :: seq118.drop 6 := by decide
    have hd1 : seq118.drop 5 = false :: seq118.drop 6 := by decide
    have hc : dotSpin seq118 (seq118.drop 5) = (-1) := lag_cert seq118 (seq118.drop 5) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_5]
    decide
  have h_3 : labsEnergyFrom seq118 (seq118.drop 3) = 769 := by
    have hdk : seq118.drop 3 = false :: false :: seq118.drop 5 := by decide
    have hd1 : seq118.drop 4 = false :: seq118.drop 5 := by decide
    have hc : dotSpin seq118 (seq118.drop 4) = (8) := lag_cert seq118 (seq118.drop 4) (8) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_4]
    decide
  have h_2 : labsEnergyFrom seq118 (seq118.drop 2) = 794 := by
    have hdk : seq118.drop 2 = false :: false :: seq118.drop 4 := by decide
    have hd1 : seq118.drop 3 = false :: seq118.drop 4 := by decide
    have hc : dotSpin seq118 (seq118.drop 3) = (-5) := lag_cert seq118 (seq118.drop 3) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_3]
    decide
  have h_1 : labsEnergyFrom seq118 (seq118.drop 1) = 798 := by
    have hdk : seq118.drop 1 = false :: false :: seq118.drop 3 := by decide
    have hd1 : seq118.drop 2 = false :: seq118.drop 3 := by decide
    have hc : dotSpin seq118 (seq118.drop 2) = (-2) := lag_cert seq118 (seq118.drop 2) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_2]
    decide
  have h_0 : labsEnergyFrom seq118 (seq118.drop 0) = 799 := by
    have hdk : seq118.drop 0 = false :: false :: seq118.drop 2 := by decide
    have hd1 : seq118.drop 1 = false :: seq118.drop 2 := by decide
    have hc : dotSpin seq118 (seq118.drop 1) = (-1) := lag_cert seq118 (seq118.drop 1) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_1]
    decide
  exact h_0

theorem record_N118_verified :
    seq118.length = 118 ∧
    labsEnergy seq118 = 799 ∧
    labsEnergy seq118 < 807 ∧
    seq118.length * seq118.length * 1000 > 2 * labsEnergy seq118 * 8713 := by
  have hlen : seq118.length = 118 := by decide
  have he : labsEnergy seq118 = 799 := seq118_energy_eq
  exact ⟨hlen, he, by omega, by rw [hlen, he]; omega⟩

/-- Improved LABS sequence for N = 119 (E = 771 < BKV 787, hex = 84AD68060864EE7989E1A6C0BA7550). -/
def seq119 : List Bool :=
  [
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

private theorem seq119_energy_eq : labsEnergy seq119 = 771 := by
  have h_118 : labsEnergyFrom seq119 (seq119.drop 118) = 0 := by decide
  have h_117 : labsEnergyFrom seq119 (seq119.drop 117) = 1 := by
    have hdk : seq119.drop 117 = false :: false :: seq119.drop 119 := by decide
    have hd1 : seq119.drop 118 = false :: seq119.drop 119 := by decide
    have hc : dotSpin seq119 (seq119.drop 118) = (-1) := lag_cert seq119 (seq119.drop 118) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_118]
    decide
  have h_116 : labsEnergyFrom seq119 (seq119.drop 116) = 1 := by
    have hdk : seq119.drop 116 = false :: false :: seq119.drop 118 := by decide
    have hd1 : seq119.drop 117 = false :: seq119.drop 118 := by decide
    have hc : dotSpin seq119 (seq119.drop 117) = (0) := lag_cert seq119 (seq119.drop 117) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_117]
    decide
  have h_115 : labsEnergyFrom seq119 (seq119.drop 115) = 2 := by
    have hdk : seq119.drop 115 = true :: false :: seq119.drop 117 := by decide
    have hd1 : seq119.drop 116 = false :: seq119.drop 117 := by decide
    have hc : dotSpin seq119 (seq119.drop 116) = (1) := lag_cert seq119 (seq119.drop 116) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_116]
    decide
  have h_114 : labsEnergyFrom seq119 (seq119.drop 114) = 18 := by
    have hdk : seq119.drop 114 = false :: true :: seq119.drop 116 := by decide
    have hd1 : seq119.drop 115 = true :: seq119.drop 116 := by decide
    have hc : dotSpin seq119 (seq119.drop 115) = (4) := lag_cert seq119 (seq119.drop 115) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_115]
    decide
  have h_113 : labsEnergyFrom seq119 (seq119.drop 113) = 19 := by
    have hdk : seq119.drop 113 = true :: false :: seq119.drop 115 := by decide
    have hd1 : seq119.drop 114 = false :: seq119.drop 115 := by decide
    have hc : dotSpin seq119 (seq119.drop 114) = (1) := lag_cert seq119 (seq119.drop 114) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_114]
    decide
  have h_112 : labsEnergyFrom seq119 (seq119.drop 112) = 23 := by
    have hdk : seq119.drop 112 = false :: true :: seq119.drop 114 := by decide
    have hd1 : seq119.drop 113 = true :: seq119.drop 114 := by decide
    have hc : dotSpin seq119 (seq119.drop 113) = (2) := lag_cert seq119 (seq119.drop 113) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_113]
    decide
  have h_111 : labsEnergyFrom seq119 (seq119.drop 111) = 24 := by
    have hdk : seq119.drop 111 = true :: false :: seq119.drop 113 := by decide
    have hd1 : seq119.drop 112 = false :: seq119.drop 113 := by decide
    have hc : dotSpin seq119 (seq119.drop 112) = (-1) := lag_cert seq119 (seq119.drop 112) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_112]
    decide
  have h_110 : labsEnergyFrom seq119 (seq119.drop 110) = 28 := by
    have hdk : seq119.drop 110 = false :: true :: seq119.drop 112 := by decide
    have hd1 : seq119.drop 111 = true :: seq119.drop 112 := by decide
    have hc : dotSpin seq119 (seq119.drop 111) = (2) := lag_cert seq119 (seq119.drop 111) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_111]
    decide
  have h_109 : labsEnergyFrom seq119 (seq119.drop 109) = 29 := by
    have hdk : seq119.drop 109 = true :: false :: seq119.drop 111 := by decide
    have hd1 : seq119.drop 110 = false :: seq119.drop 111 := by decide
    have hc : dotSpin seq119 (seq119.drop 110) = (1) := lag_cert seq119 (seq119.drop 110) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_110]
    decide
  have h_108 : labsEnergyFrom seq119 (seq119.drop 108) = 29 := by
    have hdk : seq119.drop 108 = false :: true :: seq119.drop 110 := by decide
    have hd1 : seq119.drop 109 = true :: seq119.drop 110 := by decide
    have hc : dotSpin seq119 (seq119.drop 109) = (0) := lag_cert seq119 (seq119.drop 109) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_109]
    decide
  have h_107 : labsEnergyFrom seq119 (seq119.drop 107) = 30 := by
    have hdk : seq119.drop 107 = true :: false :: seq119.drop 109 := by decide
    have hd1 : seq119.drop 108 = false :: seq119.drop 109 := by decide
    have hc : dotSpin seq119 (seq119.drop 108) = (-1) := lag_cert seq119 (seq119.drop 108) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_108]
    decide
  have h_106 : labsEnergyFrom seq119 (seq119.drop 106) = 34 := by
    have hdk : seq119.drop 106 = true :: true :: seq119.drop 108 := by decide
    have hd1 : seq119.drop 107 = true :: seq119.drop 108 := by decide
    have hc : dotSpin seq119 (seq119.drop 107) = (2) := lag_cert seq119 (seq119.drop 107) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_107]
    decide
  have h_105 : labsEnergyFrom seq119 (seq119.drop 105) = 35 := by
    have hdk : seq119.drop 105 = true :: true :: seq119.drop 107 := by decide
    have hd1 : seq119.drop 106 = true :: seq119.drop 107 := by decide
    have hc : dotSpin seq119 (seq119.drop 106) = (-1) := lag_cert seq119 (seq119.drop 106) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_106]
    decide
  have h_104 : labsEnergyFrom seq119 (seq119.drop 104) = 35 := by
    have hdk : seq119.drop 104 = false :: true :: seq119.drop 106 := by decide
    have hd1 : seq119.drop 105 = true :: seq119.drop 106 := by decide
    have hc : dotSpin seq119 (seq119.drop 105) = (0) := lag_cert seq119 (seq119.drop 105) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_105]
    decide
  have h_103 : labsEnergyFrom seq119 (seq119.drop 103) = 84 := by
    have hdk : seq119.drop 103 = false :: false :: seq119.drop 105 := by decide
    have hd1 : seq119.drop 104 = false :: seq119.drop 105 := by decide
    have hc : dotSpin seq119 (seq119.drop 104) = (-7) := lag_cert seq119 (seq119.drop 104) (-7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_104]
    decide
  have h_102 : labsEnergyFrom seq119 (seq119.drop 102) = 84 := by
    have hdk : seq119.drop 102 = true :: false :: seq119.drop 104 := by decide
    have hd1 : seq119.drop 103 = false :: seq119.drop 104 := by decide
    have hc : dotSpin seq119 (seq119.drop 103) = (0) := lag_cert seq119 (seq119.drop 103) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_103]
    decide
  have h_101 : labsEnergyFrom seq119 (seq119.drop 101) = 85 := by
    have hdk : seq119.drop 101 = false :: true :: seq119.drop 103 := by decide
    have hd1 : seq119.drop 102 = true :: seq119.drop 103 := by decide
    have hc : dotSpin seq119 (seq119.drop 102) = (-1) := lag_cert seq119 (seq119.drop 102) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_102]
    decide
  have h_100 : labsEnergyFrom seq119 (seq119.drop 100) = 89 := by
    have hdk : seq119.drop 100 = true :: false :: seq119.drop 102 := by decide
    have hd1 : seq119.drop 101 = false :: seq119.drop 102 := by decide
    have hc : dotSpin seq119 (seq119.drop 101) = (2) := lag_cert seq119 (seq119.drop 101) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_101]
    decide
  have h_99 : labsEnergyFrom seq119 (seq119.drop 99) = 90 := by
    have hdk : seq119.drop 99 = true :: true :: seq119.drop 101 := by decide
    have hd1 : seq119.drop 100 = true :: seq119.drop 101 := by decide
    have hc : dotSpin seq119 (seq119.drop 100) = (-1) := lag_cert seq119 (seq119.drop 100) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_100]
    decide
  have h_98 : labsEnergyFrom seq119 (seq119.drop 98) = 94 := by
    have hdk : seq119.drop 98 = true :: true :: seq119.drop 100 := by decide
    have hd1 : seq119.drop 99 = true :: seq119.drop 100 := by decide
    have hc : dotSpin seq119 (seq119.drop 99) = (-2) := lag_cert seq119 (seq119.drop 99) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_99]
    decide
  have h_97 : labsEnergyFrom seq119 (seq119.drop 97) = 95 := by
    have hdk : seq119.drop 97 = false :: true :: seq119.drop 99 := by decide
    have hd1 : seq119.drop 98 = true :: seq119.drop 99 := by decide
    have hc : dotSpin seq119 (seq119.drop 98) = (-1) := lag_cert seq119 (seq119.drop 98) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_98]
    decide
  have h_96 : labsEnergyFrom seq119 (seq119.drop 96) = 95 := by
    have hdk : seq119.drop 96 = true :: false :: seq119.drop 98 := by decide
    have hd1 : seq119.drop 97 = false :: seq119.drop 98 := by decide
    have hc : dotSpin seq119 (seq119.drop 97) = (0) := lag_cert seq119 (seq119.drop 97) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_97]
    decide
  have h_95 : labsEnergyFrom seq119 (seq119.drop 95) = 96 := by
    have hdk : seq119.drop 95 = false :: true :: seq119.drop 97 := by decide
    have hd1 : seq119.drop 96 = true :: seq119.drop 97 := by decide
    have hc : dotSpin seq119 (seq119.drop 96) = (-1) := lag_cert seq119 (seq119.drop 96) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_96]
    decide
  have h_94 : labsEnergyFrom seq119 (seq119.drop 94) = 96 := by
    have hdk : seq119.drop 94 = false :: false :: seq119.drop 96 := by decide
    have hd1 : seq119.drop 95 = false :: seq119.drop 96 := by decide
    have hc : dotSpin seq119 (seq119.drop 95) = (0) := lag_cert seq119 (seq119.drop 95) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_95]
    decide
  have h_93 : labsEnergyFrom seq119 (seq119.drop 93) = 121 := by
    have hdk : seq119.drop 93 = false :: false :: seq119.drop 95 := by decide
    have hd1 : seq119.drop 94 = false :: seq119.drop 95 := by decide
    have hc : dotSpin seq119 (seq119.drop 94) = (5) := lag_cert seq119 (seq119.drop 94) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_94]
    decide
  have h_92 : labsEnergyFrom seq119 (seq119.drop 92) = 125 := by
    have hdk : seq119.drop 92 = false :: false :: seq119.drop 94 := by decide
    have hd1 : seq119.drop 93 = false :: seq119.drop 94 := by decide
    have hc : dotSpin seq119 (seq119.drop 93) = (2) := lag_cert seq119 (seq119.drop 93) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_93]
    decide
  have h_91 : labsEnergyFrom seq119 (seq119.drop 91) = 134 := by
    have hdk : seq119.drop 91 = false :: false :: seq119.drop 93 := by decide
    have hd1 : seq119.drop 92 = false :: seq119.drop 93 := by decide
    have hc : dotSpin seq119 (seq119.drop 92) = (3) := lag_cert seq119 (seq119.drop 92) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_92]
    decide
  have h_90 : labsEnergyFrom seq119 (seq119.drop 90) = 150 := by
    have hdk : seq119.drop 90 = false :: false :: seq119.drop 92 := by decide
    have hd1 : seq119.drop 91 = false :: seq119.drop 92 := by decide
    have hc : dotSpin seq119 (seq119.drop 91) = (4) := lag_cert seq119 (seq119.drop 91) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_91]
    decide
  have h_89 : labsEnergyFrom seq119 (seq119.drop 89) = 175 := by
    have hdk : seq119.drop 89 = true :: false :: seq119.drop 91 := by decide
    have hd1 : seq119.drop 90 = false :: seq119.drop 91 := by decide
    have hc : dotSpin seq119 (seq119.drop 90) = (5) := lag_cert seq119 (seq119.drop 90) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_90]
    decide
  have h_88 : labsEnergyFrom seq119 (seq119.drop 88) = 211 := by
    have hdk : seq119.drop 88 = true :: true :: seq119.drop 90 := by decide
    have hd1 : seq119.drop 89 = true :: seq119.drop 90 := by decide
    have hc : dotSpin seq119 (seq119.drop 89) = (6) := lag_cert seq119 (seq119.drop 89) (6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_89]
    decide
  have h_87 : labsEnergyFrom seq119 (seq119.drop 87) = 220 := by
    have hdk : seq119.drop 87 = false :: true :: seq119.drop 89 := by decide
    have hd1 : seq119.drop 88 = true :: seq119.drop 89 := by decide
    have hc : dotSpin seq119 (seq119.drop 88) = (3) := lag_cert seq119 (seq119.drop 88) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_88]
    decide
  have h_86 : labsEnergyFrom seq119 (seq119.drop 86) = 220 := by
    have hdk : seq119.drop 86 = true :: false :: seq119.drop 88 := by decide
    have hd1 : seq119.drop 87 = false :: seq119.drop 88 := by decide
    have hc : dotSpin seq119 (seq119.drop 87) = (0) := lag_cert seq119 (seq119.drop 87) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_87]
    decide
  have h_85 : labsEnergyFrom seq119 (seq119.drop 85) = 229 := by
    have hdk : seq119.drop 85 = true :: true :: seq119.drop 87 := by decide
    have hd1 : seq119.drop 86 = true :: seq119.drop 87 := by decide
    have hc : dotSpin seq119 (seq119.drop 86) = (3) := lag_cert seq119 (seq119.drop 86) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_86]
    decide
  have h_84 : labsEnergyFrom seq119 (seq119.drop 84) = 233 := by
    have hdk : seq119.drop 84 = false :: true :: seq119.drop 86 := by decide
    have hd1 : seq119.drop 85 = true :: seq119.drop 86 := by decide
    have hc : dotSpin seq119 (seq119.drop 85) = (2) := lag_cert seq119 (seq119.drop 85) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_85]
    decide
  have h_83 : labsEnergyFrom seq119 (seq119.drop 83) = 234 := by
    have hdk : seq119.drop 83 = false :: false :: seq119.drop 85 := by decide
    have hd1 : seq119.drop 84 = false :: seq119.drop 85 := by decide
    have hc : dotSpin seq119 (seq119.drop 84) = (-1) := lag_cert seq119 (seq119.drop 84) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_84]
    decide
  have h_82 : labsEnergyFrom seq119 (seq119.drop 82) = 234 := by
    have hdk : seq119.drop 82 = true :: false :: seq119.drop 84 := by decide
    have hd1 : seq119.drop 83 = false :: seq119.drop 84 := by decide
    have hc : dotSpin seq119 (seq119.drop 83) = (0) := lag_cert seq119 (seq119.drop 83) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_83]
    decide
  have h_81 : labsEnergyFrom seq119 (seq119.drop 81) = 243 := by
    have hdk : seq119.drop 81 = false :: true :: seq119.drop 83 := by decide
    have hd1 : seq119.drop 82 = true :: seq119.drop 83 := by decide
    have hc : dotSpin seq119 (seq119.drop 82) = (-3) := lag_cert seq119 (seq119.drop 82) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_82]
    decide
  have h_80 : labsEnergyFrom seq119 (seq119.drop 80) = 247 := by
    have hdk : seq119.drop 80 = true :: false :: seq119.drop 82 := by decide
    have hd1 : seq119.drop 81 = false :: seq119.drop 82 := by decide
    have hc : dotSpin seq119 (seq119.drop 81) = (2) := lag_cert seq119 (seq119.drop 81) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_81]
    decide
  have h_79 : labsEnergyFrom seq119 (seq119.drop 79) = 248 := by
    have hdk : seq119.drop 79 = true :: true :: seq119.drop 81 := by decide
    have hd1 : seq119.drop 80 = true :: seq119.drop 81 := by decide
    have hc : dotSpin seq119 (seq119.drop 80) = (1) := lag_cert seq119 (seq119.drop 80) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_80]
    decide
  have h_78 : labsEnergyFrom seq119 (seq119.drop 78) = 248 := by
    have hdk : seq119.drop 78 = false :: true :: seq119.drop 80 := by decide
    have hd1 : seq119.drop 79 = true :: seq119.drop 80 := by decide
    have hc : dotSpin seq119 (seq119.drop 79) = (0) := lag_cert seq119 (seq119.drop 79) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_79]
    decide
  have h_77 : labsEnergyFrom seq119 (seq119.drop 77) = 257 := by
    have hdk : seq119.drop 77 = false :: false :: seq119.drop 79 := by decide
    have hd1 : seq119.drop 78 = false :: seq119.drop 79 := by decide
    have hc : dotSpin seq119 (seq119.drop 78) = (-3) := lag_cert seq119 (seq119.drop 78) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_78]
    decide
  have h_76 : labsEnergyFrom seq119 (seq119.drop 76) = 257 := by
    have hdk : seq119.drop 76 = false :: false :: seq119.drop 78 := by decide
    have hd1 : seq119.drop 77 = false :: seq119.drop 78 := by decide
    have hc : dotSpin seq119 (seq119.drop 77) = (0) := lag_cert seq119 (seq119.drop 77) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_77]
    decide
  have h_75 : labsEnergyFrom seq119 (seq119.drop 75) = 258 := by
    have hdk : seq119.drop 75 = false :: false :: seq119.drop 77 := by decide
    have hd1 : seq119.drop 76 = false :: seq119.drop 77 := by decide
    have hc : dotSpin seq119 (seq119.drop 76) = (-1) := lag_cert seq119 (seq119.drop 76) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_76]
    decide
  have h_74 : labsEnergyFrom seq119 (seq119.drop 74) = 274 := by
    have hdk : seq119.drop 74 = true :: false :: seq119.drop 76 := by decide
    have hd1 : seq119.drop 75 = false :: seq119.drop 76 := by decide
    have hc : dotSpin seq119 (seq119.drop 75) = (-4) := lag_cert seq119 (seq119.drop 75) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_75]
    decide
  have h_73 : labsEnergyFrom seq119 (seq119.drop 73) = 275 := by
    have hdk : seq119.drop 73 = true :: true :: seq119.drop 75 := by decide
    have hd1 : seq119.drop 74 = true :: seq119.drop 75 := by decide
    have hc : dotSpin seq119 (seq119.drop 74) = (-1) := lag_cert seq119 (seq119.drop 74) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_74]
    decide
  have h_72 : labsEnergyFrom seq119 (seq119.drop 72) = 275 := by
    have hdk : seq119.drop 72 = true :: true :: seq119.drop 74 := by decide
    have hd1 : seq119.drop 73 = true :: seq119.drop 74 := by decide
    have hc : dotSpin seq119 (seq119.drop 73) = (0) := lag_cert seq119 (seq119.drop 73) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_73]
    decide
  have h_71 : labsEnergyFrom seq119 (seq119.drop 71) = 276 := by
    have hdk : seq119.drop 71 = true :: true :: seq119.drop 73 := by decide
    have hd1 : seq119.drop 72 = true :: seq119.drop 73 := by decide
    have hc : dotSpin seq119 (seq119.drop 72) = (-1) := lag_cert seq119 (seq119.drop 72) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_72]
    decide
  have h_70 : labsEnergyFrom seq119 (seq119.drop 70) = 280 := by
    have hdk : seq119.drop 70 = false :: true :: seq119.drop 72 := by decide
    have hd1 : seq119.drop 71 = true :: seq119.drop 72 := by decide
    have hc : dotSpin seq119 (seq119.drop 71) = (2) := lag_cert seq119 (seq119.drop 71) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_71]
    decide
  have h_69 : labsEnergyFrom seq119 (seq119.drop 69) = 305 := by
    have hdk : seq119.drop 69 = false :: false :: seq119.drop 71 := by decide
    have hd1 : seq119.drop 70 = false :: seq119.drop 71 := by decide
    have hc : dotSpin seq119 (seq119.drop 70) = (5) := lag_cert seq119 (seq119.drop 70) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_70]
    decide
  have h_68 : labsEnergyFrom seq119 (seq119.drop 68) = 321 := by
    have hdk : seq119.drop 68 = true :: false :: seq119.drop 70 := by decide
    have hd1 : seq119.drop 69 = false :: seq119.drop 70 := by decide
    have hc : dotSpin seq119 (seq119.drop 69) = (4) := lag_cert seq119 (seq119.drop 69) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_69]
    decide
  have h_67 : labsEnergyFrom seq119 (seq119.drop 67) = 322 := by
    have hdk : seq119.drop 67 = false :: true :: seq119.drop 69 := by decide
    have hd1 : seq119.drop 68 = true :: seq119.drop 69 := by decide
    have hc : dotSpin seq119 (seq119.drop 68) = (1) := lag_cert seq119 (seq119.drop 68) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_68]
    decide
  have h_66 : labsEnergyFrom seq119 (seq119.drop 66) = 326 := by
    have hdk : seq119.drop 66 = false :: false :: seq119.drop 68 := by decide
    have hd1 : seq119.drop 67 = false :: seq119.drop 68 := by decide
    have hc : dotSpin seq119 (seq119.drop 67) = (-2) := lag_cert seq119 (seq119.drop 67) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_67]
    decide
  have h_65 : labsEnergyFrom seq119 (seq119.drop 65) = 327 := by
    have hdk : seq119.drop 65 = false :: false :: seq119.drop 67 := by decide
    have hd1 : seq119.drop 66 = false :: seq119.drop 67 := by decide
    have hc : dotSpin seq119 (seq119.drop 66) = (1) := lag_cert seq119 (seq119.drop 66) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_66]
    decide
  have h_64 : labsEnergyFrom seq119 (seq119.drop 64) = 343 := by
    have hdk : seq119.drop 64 = true :: false :: seq119.drop 66 := by decide
    have hd1 : seq119.drop 65 = false :: seq119.drop 66 := by decide
    have hc : dotSpin seq119 (seq119.drop 65) = (-4) := lag_cert seq119 (seq119.drop 65) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_65]
    decide
  have h_63 : labsEnergyFrom seq119 (seq119.drop 63) = 344 := by
    have hdk : seq119.drop 63 = true :: true :: seq119.drop 65 := by decide
    have hd1 : seq119.drop 64 = true :: seq119.drop 65 := by decide
    have hc : dotSpin seq119 (seq119.drop 64) = (1) := lag_cert seq119 (seq119.drop 64) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_64]
    decide
  have h_62 : labsEnergyFrom seq119 (seq119.drop 62) = 344 := by
    have hdk : seq119.drop 62 = false :: true :: seq119.drop 64 := by decide
    have hd1 : seq119.drop 63 = true :: seq119.drop 64 := by decide
    have hc : dotSpin seq119 (seq119.drop 63) = (0) := lag_cert seq119 (seq119.drop 63) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_63]
    decide
  have h_61 : labsEnergyFrom seq119 (seq119.drop 61) = 353 := by
    have hdk : seq119.drop 61 = false :: false :: seq119.drop 63 := by decide
    have hd1 : seq119.drop 62 = false :: seq119.drop 63 := by decide
    have hc : dotSpin seq119 (seq119.drop 62) = (-3) := lag_cert seq119 (seq119.drop 62) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_62]
    decide
  have h_60 : labsEnergyFrom seq119 (seq119.drop 60) = 353 := by
    have hdk : seq119.drop 60 = true :: false :: seq119.drop 62 := by decide
    have hd1 : seq119.drop 61 = false :: seq119.drop 62 := by decide
    have hc : dotSpin seq119 (seq119.drop 61) = (0) := lag_cert seq119 (seq119.drop 61) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_61]
    decide
  have h_59 : labsEnergyFrom seq119 (seq119.drop 59) = 354 := by
    have hdk : seq119.drop 59 = true :: true :: seq119.drop 61 := by decide
    have hd1 : seq119.drop 60 = true :: seq119.drop 61 := by decide
    have hc : dotSpin seq119 (seq119.drop 60) = (1) := lag_cert seq119 (seq119.drop 60) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_60]
    decide
  have h_58 : labsEnergyFrom seq119 (seq119.drop 58) = 390 := by
    have hdk : seq119.drop 58 = true :: true :: seq119.drop 60 := by decide
    have hd1 : seq119.drop 59 = true :: seq119.drop 60 := by decide
    have hc : dotSpin seq119 (seq119.drop 59) = (6) := lag_cert seq119 (seq119.drop 59) (6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_59]
    decide
  have h_57 : labsEnergyFrom seq119 (seq119.drop 57) = 391 := by
    have hdk : seq119.drop 57 = true :: true :: seq119.drop 59 := by decide
    have hd1 : seq119.drop 58 = true :: seq119.drop 59 := by decide
    have hc : dotSpin seq119 (seq119.drop 58) = (-1) := lag_cert seq119 (seq119.drop 58) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_58]
    decide
  have h_56 : labsEnergyFrom seq119 (seq119.drop 56) = 395 := by
    have hdk : seq119.drop 56 = false :: true :: seq119.drop 58 := by decide
    have hd1 : seq119.drop 57 = true :: seq119.drop 58 := by decide
    have hc : dotSpin seq119 (seq119.drop 57) = (2) := lag_cert seq119 (seq119.drop 57) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_57]
    decide
  have h_55 : labsEnergyFrom seq119 (seq119.drop 55) = 404 := by
    have hdk : seq119.drop 55 = false :: false :: seq119.drop 57 := by decide
    have hd1 : seq119.drop 56 = false :: seq119.drop 57 := by decide
    have hc : dotSpin seq119 (seq119.drop 56) = (3) := lag_cert seq119 (seq119.drop 56) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_56]
    decide
  have h_54 : labsEnergyFrom seq119 (seq119.drop 54) = 408 := by
    have hdk : seq119.drop 54 = true :: false :: seq119.drop 56 := by decide
    have hd1 : seq119.drop 55 = false :: seq119.drop 56 := by decide
    have hc : dotSpin seq119 (seq119.drop 55) = (2) := lag_cert seq119 (seq119.drop 55) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_55]
    decide
  have h_53 : labsEnergyFrom seq119 (seq119.drop 53) = 409 := by
    have hdk : seq119.drop 53 = true :: true :: seq119.drop 55 := by decide
    have hd1 : seq119.drop 54 = true :: seq119.drop 55 := by decide
    have hc : dotSpin seq119 (seq119.drop 54) = (-1) := lag_cert seq119 (seq119.drop 54) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_54]
    decide
  have h_52 : labsEnergyFrom seq119 (seq119.drop 52) = 445 := by
    have hdk : seq119.drop 52 = true :: true :: seq119.drop 54 := by decide
    have hd1 : seq119.drop 53 = true :: seq119.drop 54 := by decide
    have hc : dotSpin seq119 (seq119.drop 53) = (6) := lag_cert seq119 (seq119.drop 53) (6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_53]
    decide
  have h_51 : labsEnergyFrom seq119 (seq119.drop 51) = 446 := by
    have hdk : seq119.drop 51 = false :: true :: seq119.drop 53 := by decide
    have hd1 : seq119.drop 52 = true :: seq119.drop 53 := by decide
    have hc : dotSpin seq119 (seq119.drop 52) = (1) := lag_cert seq119 (seq119.drop 52) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_52]
    decide
  have h_50 : labsEnergyFrom seq119 (seq119.drop 50) = 450 := by
    have hdk : seq119.drop 50 = true :: false :: seq119.drop 52 := by decide
    have hd1 : seq119.drop 51 = false :: seq119.drop 52 := by decide
    have hc : dotSpin seq119 (seq119.drop 51) = (-2) := lag_cert seq119 (seq119.drop 51) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_51]
    decide
  have h_49 : labsEnergyFrom seq119 (seq119.drop 49) = 459 := by
    have hdk : seq119.drop 49 = true :: true :: seq119.drop 51 := by decide
    have hd1 : seq119.drop 50 = true :: seq119.drop 51 := by decide
    have hc : dotSpin seq119 (seq119.drop 50) = (3) := lag_cert seq119 (seq119.drop 50) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_50]
    decide
  have h_48 : labsEnergyFrom seq119 (seq119.drop 48) = 463 := by
    have hdk : seq119.drop 48 = true :: true :: seq119.drop 50 := by decide
    have hd1 : seq119.drop 49 = true :: seq119.drop 50 := by decide
    have hc : dotSpin seq119 (seq119.drop 49) = (-2) := lag_cert seq119 (seq119.drop 49) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_49]
    decide
  have h_47 : labsEnergyFrom seq119 (seq119.drop 47) = 464 := by
    have hdk : seq119.drop 47 = false :: true :: seq119.drop 49 := by decide
    have hd1 : seq119.drop 48 = true :: seq119.drop 49 := by decide
    have hc : dotSpin seq119 (seq119.drop 48) = (1) := lag_cert seq119 (seq119.drop 48) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_48]
    decide
  have h_46 : labsEnergyFrom seq119 (seq119.drop 46) = 464 := by
    have hdk : seq119.drop 46 = false :: false :: seq119.drop 48 := by decide
    have hd1 : seq119.drop 47 = false :: seq119.drop 48 := by decide
    have hc : dotSpin seq119 (seq119.drop 47) = (0) := lag_cert seq119 (seq119.drop 47) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_47]
    decide
  have h_45 : labsEnergyFrom seq119 (seq119.drop 45) = 489 := by
    have hdk : seq119.drop 45 = true :: false :: seq119.drop 47 := by decide
    have hd1 : seq119.drop 46 = false :: seq119.drop 47 := by decide
    have hc : dotSpin seq119 (seq119.drop 46) = (-5) := lag_cert seq119 (seq119.drop 46) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_46]
    decide
  have h_44 : labsEnergyFrom seq119 (seq119.drop 44) = 505 := by
    have hdk : seq119.drop 44 = false :: true :: seq119.drop 46 := by decide
    have hd1 : seq119.drop 45 = true :: seq119.drop 46 := by decide
    have hc : dotSpin seq119 (seq119.drop 45) = (-4) := lag_cert seq119 (seq119.drop 45) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_45]
    decide
  have h_43 : labsEnergyFrom seq119 (seq119.drop 43) = 514 := by
    have hdk : seq119.drop 43 = false :: false :: seq119.drop 45 := by decide
    have hd1 : seq119.drop 44 = false :: seq119.drop 45 := by decide
    have hc : dotSpin seq119 (seq119.drop 44) = (3) := lag_cert seq119 (seq119.drop 44) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_44]
    decide
  have h_42 : labsEnergyFrom seq119 (seq119.drop 42) = 530 := by
    have hdk : seq119.drop 42 = true :: false :: seq119.drop 44 := by decide
    have hd1 : seq119.drop 43 = false :: seq119.drop 44 := by decide
    have hc : dotSpin seq119 (seq119.drop 43) = (4) := lag_cert seq119 (seq119.drop 43) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_43]
    decide
  have h_41 : labsEnergyFrom seq119 (seq119.drop 41) = 539 := by
    have hdk : seq119.drop 41 = true :: true :: seq119.drop 43 := by decide
    have hd1 : seq119.drop 42 = true :: seq119.drop 43 := by decide
    have hc : dotSpin seq119 (seq119.drop 42) = (3) := lag_cert seq119 (seq119.drop 42) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_42]
    decide
  have h_40 : labsEnergyFrom seq119 (seq119.drop 40) = 543 := by
    have hdk : seq119.drop 40 = false :: true :: seq119.drop 42 := by decide
    have hd1 : seq119.drop 41 = true :: seq119.drop 42 := by decide
    have hc : dotSpin seq119 (seq119.drop 41) = (2) := lag_cert seq119 (seq119.drop 41) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_41]
    decide
  have h_39 : labsEnergyFrom seq119 (seq119.drop 39) = 552 := by
    have hdk : seq119.drop 39 = false :: false :: seq119.drop 41 := by decide
    have hd1 : seq119.drop 40 = false :: seq119.drop 41 := by decide
    have hc : dotSpin seq119 (seq119.drop 40) = (3) := lag_cert seq119 (seq119.drop 40) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_40]
    decide
  have h_38 : labsEnergyFrom seq119 (seq119.drop 38) = 556 := by
    have hdk : seq119.drop 38 = false :: false :: seq119.drop 40 := by decide
    have hd1 : seq119.drop 39 = false :: seq119.drop 40 := by decide
    have hc : dotSpin seq119 (seq119.drop 39) = (-2) := lag_cert seq119 (seq119.drop 39) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_39]
    decide
  have h_37 : labsEnergyFrom seq119 (seq119.drop 37) = 565 := by
    have hdk : seq119.drop 37 = false :: false :: seq119.drop 39 := by decide
    have hd1 : seq119.drop 38 = false :: seq119.drop 39 := by decide
    have hc : dotSpin seq119 (seq119.drop 38) = (-3) := lag_cert seq119 (seq119.drop 38) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_38]
    decide
  have h_36 : labsEnergyFrom seq119 (seq119.drop 36) = 601 := by
    have hdk : seq119.drop 36 = true :: false :: seq119.drop 38 := by decide
    have hd1 : seq119.drop 37 = false :: seq119.drop 38 := by decide
    have hc : dotSpin seq119 (seq119.drop 37) = (6) := lag_cert seq119 (seq119.drop 37) (6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_37]
    decide
  have h_35 : labsEnergyFrom seq119 (seq119.drop 35) = 602 := by
    have hdk : seq119.drop 35 = false :: true :: seq119.drop 37 := by decide
    have hd1 : seq119.drop 36 = true :: seq119.drop 37 := by decide
    have hc : dotSpin seq119 (seq119.drop 36) = (-1) := lag_cert seq119 (seq119.drop 36) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_36]
    decide
  have h_34 : labsEnergyFrom seq119 (seq119.drop 34) = 602 := by
    have hdk : seq119.drop 34 = false :: false :: seq119.drop 36 := by decide
    have hd1 : seq119.drop 35 = false :: seq119.drop 36 := by decide
    have hc : dotSpin seq119 (seq119.drop 35) = (0) := lag_cert seq119 (seq119.drop 35) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_35]
    decide
  have h_33 : labsEnergyFrom seq119 (seq119.drop 33) = 611 := by
    have hdk : seq119.drop 33 = false :: false :: seq119.drop 35 := by decide
    have hd1 : seq119.drop 34 = false :: seq119.drop 35 := by decide
    have hc : dotSpin seq119 (seq119.drop 34) = (-3) := lag_cert seq119 (seq119.drop 34) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_34]
    decide
  have h_32 : labsEnergyFrom seq119 (seq119.drop 32) = 627 := by
    have hdk : seq119.drop 32 = false :: false :: seq119.drop 34 := by decide
    have hd1 : seq119.drop 33 = false :: seq119.drop 34 := by decide
    have hc : dotSpin seq119 (seq119.drop 33) = (-4) := lag_cert seq119 (seq119.drop 33) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_33]
    decide
  have h_31 : labsEnergyFrom seq119 (seq119.drop 31) = 636 := by
    have hdk : seq119.drop 31 = false :: false :: seq119.drop 33 := by decide
    have hd1 : seq119.drop 32 = false :: seq119.drop 33 := by decide
    have hc : dotSpin seq119 (seq119.drop 32) = (3) := lag_cert seq119 (seq119.drop 32) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_32]
    decide
  have h_30 : labsEnergyFrom seq119 (seq119.drop 30) = 636 := by
    have hdk : seq119.drop 30 = true :: false :: seq119.drop 32 := by decide
    have hd1 : seq119.drop 31 = false :: seq119.drop 32 := by decide
    have hc : dotSpin seq119 (seq119.drop 31) = (0) := lag_cert seq119 (seq119.drop 31) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_31]
    decide
  have h_29 : labsEnergyFrom seq119 (seq119.drop 29) = 637 := by
    have hdk : seq119.drop 29 = true :: true :: seq119.drop 31 := by decide
    have hd1 : seq119.drop 30 = true :: seq119.drop 31 := by decide
    have hc : dotSpin seq119 (seq119.drop 30) = (1) := lag_cert seq119 (seq119.drop 30) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_30]
    decide
  have h_28 : labsEnergyFrom seq119 (seq119.drop 28) = 641 := by
    have hdk : seq119.drop 28 = false :: true :: seq119.drop 30 := by decide
    have hd1 : seq119.drop 29 = true :: seq119.drop 30 := by decide
    have hc : dotSpin seq119 (seq119.drop 29) = (-2) := lag_cert seq119 (seq119.drop 29) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_29]
    decide
  have h_27 : labsEnergyFrom seq119 (seq119.drop 27) = 650 := by
    have hdk : seq119.drop 27 = false :: false :: seq119.drop 29 := by decide
    have hd1 : seq119.drop 28 = false :: seq119.drop 29 := by decide
    have hc : dotSpin seq119 (seq119.drop 28) = (3) := lag_cert seq119 (seq119.drop 28) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_28]
    decide
  have h_26 : labsEnergyFrom seq119 (seq119.drop 26) = 650 := by
    have hdk : seq119.drop 26 = false :: false :: seq119.drop 28 := by decide
    have hd1 : seq119.drop 27 = false :: seq119.drop 28 := by decide
    have hc : dotSpin seq119 (seq119.drop 27) = (0) := lag_cert seq119 (seq119.drop 27) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_27]
    decide
  have h_25 : labsEnergyFrom seq119 (seq119.drop 25) = 659 := by
    have hdk : seq119.drop 25 = false :: false :: seq119.drop 27 := by decide
    have hd1 : seq119.drop 26 = false :: seq119.drop 27 := by decide
    have hc : dotSpin seq119 (seq119.drop 26) = (-3) := lag_cert seq119 (seq119.drop 26) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_26]
    decide
  have h_24 : labsEnergyFrom seq119 (seq119.drop 24) = 663 := by
    have hdk : seq119.drop 24 = false :: false :: seq119.drop 26 := by decide
    have hd1 : seq119.drop 25 = false :: seq119.drop 26 := by decide
    have hc : dotSpin seq119 (seq119.drop 25) = (2) := lag_cert seq119 (seq119.drop 25) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_25]
    decide
  have h_23 : labsEnergyFrom seq119 (seq119.drop 23) = 664 := by
    have hdk : seq119.drop 23 = false :: false :: seq119.drop 25 := by decide
    have hd1 : seq119.drop 24 = false :: seq119.drop 25 := by decide
    have hc : dotSpin seq119 (seq119.drop 24) = (-1) := lag_cert seq119 (seq119.drop 24) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_24]
    decide
  have h_22 : labsEnergyFrom seq119 (seq119.drop 22) = 680 := by
    have hdk : seq119.drop 22 = false :: false :: seq119.drop 24 := by decide
    have hd1 : seq119.drop 23 = false :: seq119.drop 24 := by decide
    have hc : dotSpin seq119 (seq119.drop 23) = (4) := lag_cert seq119 (seq119.drop 23) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_23]
    decide
  have h_21 : labsEnergyFrom seq119 (seq119.drop 21) = 689 := by
    have hdk : seq119.drop 21 = false :: false :: seq119.drop 23 := by decide
    have hd1 : seq119.drop 22 = false :: seq119.drop 23 := by decide
    have hc : dotSpin seq119 (seq119.drop 22) = (3) := lag_cert seq119 (seq119.drop 22) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_22]
    decide
  have h_20 : labsEnergyFrom seq119 (seq119.drop 20) = 689 := by
    have hdk : seq119.drop 20 = true :: false :: seq119.drop 22 := by decide
    have hd1 : seq119.drop 21 = false :: seq119.drop 22 := by decide
    have hc : dotSpin seq119 (seq119.drop 21) = (0) := lag_cert seq119 (seq119.drop 21) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_21]
    decide
  have h_19 : labsEnergyFrom seq119 (seq119.drop 19) = 698 := by
    have hdk : seq119.drop 19 = false :: true :: seq119.drop 21 := by decide
    have hd1 : seq119.drop 20 = true :: seq119.drop 21 := by decide
    have hc : dotSpin seq119 (seq119.drop 20) = (-3) := lag_cert seq119 (seq119.drop 20) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_20]
    decide
  have h_18 : labsEnergyFrom seq119 (seq119.drop 18) = 714 := by
    have hdk : seq119.drop 18 = true :: false :: seq119.drop 20 := by decide
    have hd1 : seq119.drop 19 = false :: seq119.drop 20 := by decide
    have hc : dotSpin seq119 (seq119.drop 19) = (-4) := lag_cert seq119 (seq119.drop 19) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_19]
    decide
  have h_17 : labsEnergyFrom seq119 (seq119.drop 17) = 723 := by
    have hdk : seq119.drop 17 = true :: true :: seq119.drop 19 := by decide
    have hd1 : seq119.drop 18 = true :: seq119.drop 19 := by decide
    have hc : dotSpin seq119 (seq119.drop 18) = (-3) := lag_cert seq119 (seq119.drop 18) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_18]
    decide
  have h_16 : labsEnergyFrom seq119 (seq119.drop 16) = 723 := by
    have hdk : seq119.drop 16 = false :: true :: seq119.drop 18 := by decide
    have hd1 : seq119.drop 17 = true :: seq119.drop 18 := by decide
    have hc : dotSpin seq119 (seq119.drop 17) = (0) := lag_cert seq119 (seq119.drop 17) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_17]
    decide
  have h_15 : labsEnergyFrom seq119 (seq119.drop 15) = 724 := by
    have hdk : seq119.drop 15 = true :: false :: seq119.drop 17 := by decide
    have hd1 : seq119.drop 16 = false :: seq119.drop 17 := by decide
    have hc : dotSpin seq119 (seq119.drop 16) = (-1) := lag_cert seq119 (seq119.drop 16) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_16]
    decide
  have h_14 : labsEnergyFrom seq119 (seq119.drop 14) = 728 := by
    have hdk : seq119.drop 14 = false :: true :: seq119.drop 16 := by decide
    have hd1 : seq119.drop 15 = true :: seq119.drop 16 := by decide
    have hc : dotSpin seq119 (seq119.drop 15) = (2) := lag_cert seq119 (seq119.drop 15) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_15]
    decide
  have h_13 : labsEnergyFrom seq119 (seq119.drop 13) = 729 := by
    have hdk : seq119.drop 13 = true :: false :: seq119.drop 15 := by decide
    have hd1 : seq119.drop 14 = false :: seq119.drop 15 := by decide
    have hc : dotSpin seq119 (seq119.drop 14) = (-1) := lag_cert seq119 (seq119.drop 14) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_14]
    decide
  have h_12 : labsEnergyFrom seq119 (seq119.drop 12) = 729 := by
    have hdk : seq119.drop 12 = true :: true :: seq119.drop 14 := by decide
    have hd1 : seq119.drop 13 = true :: seq119.drop 14 := by decide
    have hc : dotSpin seq119 (seq119.drop 13) = (0) := lag_cert seq119 (seq119.drop 13) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_13]
    decide
  have h_11 : labsEnergyFrom seq119 (seq119.drop 11) = 730 := by
    have hdk : seq119.drop 11 = false :: true :: seq119.drop 13 := by decide
    have hd1 : seq119.drop 12 = true :: seq119.drop 13 := by decide
    have hc : dotSpin seq119 (seq119.drop 12) = (1) := lag_cert seq119 (seq119.drop 12) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_12]
    decide
  have h_10 : labsEnergyFrom seq119 (seq119.drop 10) = 730 := by
    have hdk : seq119.drop 10 = true :: false :: seq119.drop 12 := by decide
    have hd1 : seq119.drop 11 = false :: seq119.drop 12 := by decide
    have hc : dotSpin seq119 (seq119.drop 11) = (0) := lag_cert seq119 (seq119.drop 11) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_11]
    decide
  have h_9 : labsEnergyFrom seq119 (seq119.drop 9) = 739 := by
    have hdk : seq119.drop 9 = false :: true :: seq119.drop 11 := by decide
    have hd1 : seq119.drop 10 = true :: seq119.drop 11 := by decide
    have hc : dotSpin seq119 (seq119.drop 10) = (3) := lag_cert seq119 (seq119.drop 10) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_10]
    decide
  have h_8 : labsEnergyFrom seq119 (seq119.drop 8) = 743 := by
    have hdk : seq119.drop 8 = true :: false :: seq119.drop 10 := by decide
    have hd1 : seq119.drop 9 = false :: seq119.drop 10 := by decide
    have hc : dotSpin seq119 (seq119.drop 9) = (2) := lag_cert seq119 (seq119.drop 9) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_9]
    decide
  have h_7 : labsEnergyFrom seq119 (seq119.drop 7) = 744 := by
    have hdk : seq119.drop 7 = false :: true :: seq119.drop 9 := by decide
    have hd1 : seq119.drop 8 = true :: seq119.drop 9 := by decide
    have hc : dotSpin seq119 (seq119.drop 8) = (1) := lag_cert seq119 (seq119.drop 8) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_8]
    decide
  have h_6 : labsEnergyFrom seq119 (seq119.drop 6) = 760 := by
    have hdk : seq119.drop 6 = false :: false :: seq119.drop 8 := by decide
    have hd1 : seq119.drop 7 = false :: seq119.drop 8 := by decide
    have hc : dotSpin seq119 (seq119.drop 7) = (4) := lag_cert seq119 (seq119.drop 7) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_7]
    decide
  have h_5 : labsEnergyFrom seq119 (seq119.drop 5) = 761 := by
    have hdk : seq119.drop 5 = true :: false :: seq119.drop 7 := by decide
    have hd1 : seq119.drop 6 = false :: seq119.drop 7 := by decide
    have hc : dotSpin seq119 (seq119.drop 6) = (1) := lag_cert seq119 (seq119.drop 6) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_6]
    decide
  have h_4 : labsEnergyFrom seq119 (seq119.drop 4) = 765 := by
    have hdk : seq119.drop 4 = false :: true :: seq119.drop 6 := by decide
    have hd1 : seq119.drop 5 = true :: seq119.drop 6 := by decide
    have hc : dotSpin seq119 (seq119.drop 5) = (2) := lag_cert seq119 (seq119.drop 5) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_5]
    decide
  have h_3 : labsEnergyFrom seq119 (seq119.drop 3) = 766 := by
    have hdk : seq119.drop 3 = false :: false :: seq119.drop 5 := by decide
    have hd1 : seq119.drop 4 = false :: seq119.drop 5 := by decide
    have hc : dotSpin seq119 (seq119.drop 4) = (-1) := lag_cert seq119 (seq119.drop 4) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_4]
    decide
  have h_2 : labsEnergyFrom seq119 (seq119.drop 2) = 770 := by
    have hdk : seq119.drop 2 = false :: false :: seq119.drop 4 := by decide
    have hd1 : seq119.drop 3 = false :: seq119.drop 4 := by decide
    have hc : dotSpin seq119 (seq119.drop 3) = (-2) := lag_cert seq119 (seq119.drop 3) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_3]
    decide
  have h_1 : labsEnergyFrom seq119 (seq119.drop 1) = 771 := by
    have hdk : seq119.drop 1 = false :: false :: seq119.drop 3 := by decide
    have hd1 : seq119.drop 2 = false :: seq119.drop 3 := by decide
    have hc : dotSpin seq119 (seq119.drop 2) = (-1) := lag_cert seq119 (seq119.drop 2) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_2]
    decide
  have h_0 : labsEnergyFrom seq119 (seq119.drop 0) = 771 := by
    have hdk : seq119.drop 0 = true :: false :: seq119.drop 2 := by decide
    have hd1 : seq119.drop 1 = false :: seq119.drop 2 := by decide
    have hc : dotSpin seq119 (seq119.drop 1) = (0) := lag_cert seq119 (seq119.drop 1) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_1]
    decide
  exact h_0

theorem record_N119_verified :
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

/-- Benchmark witness for N = 66 (E = 257). -/
def bench66 : List Bool :=
  [
    true, true, false, true, false, false, true, false, true, false, false, true,
    false, true, true, false, false, true, true, false, false, false, false, false,
    false, false, false, false, false, false, true, true, false, false, true, true,
    false, true, false, true, false, true, false, true, false, true, true, false,
    false, true, true, false, false, false, false, true, true, true, true, true,
    false, false, false, false, true, true
  ]

private theorem bench66_energy_eq : labsEnergy bench66 = 257 := by
  have h_65 : labsEnergyFrom bench66 (bench66.drop 65) = 0 := by decide
  have h_64 : labsEnergyFrom bench66 (bench66.drop 64) = 1 := by
    have hdk : bench66.drop 64 = true :: true :: bench66.drop 66 := by decide
    have hd1 : bench66.drop 65 = true :: bench66.drop 66 := by decide
    have hc : dotSpin bench66 (bench66.drop 65) = (1) := lag_cert bench66 (bench66.drop 65) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_65]
    decide
  have h_63 : labsEnergyFrom bench66 (bench66.drop 63) = 5 := by
    have hdk : bench66.drop 63 = false :: true :: bench66.drop 65 := by decide
    have hd1 : bench66.drop 64 = true :: bench66.drop 65 := by decide
    have hc : dotSpin bench66 (bench66.drop 64) = (2) := lag_cert bench66 (bench66.drop 64) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_64]
    decide
  have h_62 : labsEnergyFrom bench66 (bench66.drop 62) = 6 := by
    have hdk : bench66.drop 62 = false :: false :: bench66.drop 64 := by decide
    have hd1 : bench66.drop 63 = false :: bench66.drop 64 := by decide
    have hc : dotSpin bench66 (bench66.drop 63) = (-1) := lag_cert bench66 (bench66.drop 63) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_63]
    decide
  have h_61 : labsEnergyFrom bench66 (bench66.drop 61) = 10 := by
    have hdk : bench66.drop 61 = false :: false :: bench66.drop 63 := by decide
    have hd1 : bench66.drop 62 = false :: bench66.drop 63 := by decide
    have hc : dotSpin bench66 (bench66.drop 62) = (-2) := lag_cert bench66 (bench66.drop 62) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_62]
    decide
  have h_60 : labsEnergyFrom bench66 (bench66.drop 60) = 11 := by
    have hdk : bench66.drop 60 = false :: false :: bench66.drop 62 := by decide
    have hd1 : bench66.drop 61 = false :: bench66.drop 62 := by decide
    have hc : dotSpin bench66 (bench66.drop 61) = (-1) := lag_cert bench66 (bench66.drop 61) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_61]
    decide
  have h_59 : labsEnergyFrom bench66 (bench66.drop 59) = 27 := by
    have hdk : bench66.drop 59 = true :: false :: bench66.drop 61 := by decide
    have hd1 : bench66.drop 60 = false :: bench66.drop 61 := by decide
    have hc : dotSpin bench66 (bench66.drop 60) = (-4) := lag_cert bench66 (bench66.drop 60) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_60]
    decide
  have h_58 : labsEnergyFrom bench66 (bench66.drop 58) = 28 := by
    have hdk : bench66.drop 58 = true :: true :: bench66.drop 60 := by decide
    have hd1 : bench66.drop 59 = true :: bench66.drop 60 := by decide
    have hc : dotSpin bench66 (bench66.drop 59) = (1) := lag_cert bench66 (bench66.drop 59) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_59]
    decide
  have h_57 : labsEnergyFrom bench66 (bench66.drop 57) = 44 := by
    have hdk : bench66.drop 57 = true :: true :: bench66.drop 59 := by decide
    have hd1 : bench66.drop 58 = true :: bench66.drop 59 := by decide
    have hc : dotSpin bench66 (bench66.drop 58) = (4) := lag_cert bench66 (bench66.drop 58) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_58]
    decide
  have h_56 : labsEnergyFrom bench66 (bench66.drop 56) = 45 := by
    have hdk : bench66.drop 56 = true :: true :: bench66.drop 58 := by decide
    have hd1 : bench66.drop 57 = true :: bench66.drop 58 := by decide
    have hc : dotSpin bench66 (bench66.drop 57) = (1) := lag_cert bench66 (bench66.drop 57) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_57]
    decide
  have h_55 : labsEnergyFrom bench66 (bench66.drop 55) = 61 := by
    have hdk : bench66.drop 55 = true :: true :: bench66.drop 57 := by decide
    have hd1 : bench66.drop 56 = true :: bench66.drop 57 := by decide
    have hc : dotSpin bench66 (bench66.drop 56) = (4) := lag_cert bench66 (bench66.drop 56) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_56]
    decide
  have h_54 : labsEnergyFrom bench66 (bench66.drop 54) = 62 := by
    have hdk : bench66.drop 54 = false :: true :: bench66.drop 56 := by decide
    have hd1 : bench66.drop 55 = true :: bench66.drop 56 := by decide
    have hc : dotSpin bench66 (bench66.drop 55) = (-1) := lag_cert bench66 (bench66.drop 55) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_55]
    decide
  have h_53 : labsEnergyFrom bench66 (bench66.drop 53) = 66 := by
    have hdk : bench66.drop 53 = false :: false :: bench66.drop 55 := by decide
    have hd1 : bench66.drop 54 = false :: bench66.drop 55 := by decide
    have hc : dotSpin bench66 (bench66.drop 54) = (-2) := lag_cert bench66 (bench66.drop 54) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_54]
    decide
  have h_52 : labsEnergyFrom bench66 (bench66.drop 52) = 67 := by
    have hdk : bench66.drop 52 = false :: false :: bench66.drop 54 := by decide
    have hd1 : bench66.drop 53 = false :: bench66.drop 54 := by decide
    have hc : dotSpin bench66 (bench66.drop 53) = (-1) := lag_cert bench66 (bench66.drop 53) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_53]
    decide
  have h_51 : labsEnergyFrom bench66 (bench66.drop 51) = 71 := by
    have hdk : bench66.drop 51 = false :: false :: bench66.drop 53 := by decide
    have hd1 : bench66.drop 52 = false :: bench66.drop 53 := by decide
    have hc : dotSpin bench66 (bench66.drop 52) = (-2) := lag_cert bench66 (bench66.drop 52) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_52]
    decide
  have h_50 : labsEnergyFrom bench66 (bench66.drop 50) = 72 := by
    have hdk : bench66.drop 50 = true :: false :: bench66.drop 52 := by decide
    have hd1 : bench66.drop 51 = false :: bench66.drop 52 := by decide
    have hc : dotSpin bench66 (bench66.drop 51) = (1) := lag_cert bench66 (bench66.drop 51) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_51]
    decide
  have h_49 : labsEnergyFrom bench66 (bench66.drop 49) = 72 := by
    have hdk : bench66.drop 49 = true :: true :: bench66.drop 51 := by decide
    have hd1 : bench66.drop 50 = true :: bench66.drop 51 := by decide
    have hc : dotSpin bench66 (bench66.drop 50) = (0) := lag_cert bench66 (bench66.drop 50) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_50]
    decide
  have h_48 : labsEnergyFrom bench66 (bench66.drop 48) = 73 := by
    have hdk : bench66.drop 48 = false :: true :: bench66.drop 50 := by decide
    have hd1 : bench66.drop 49 = true :: bench66.drop 50 := by decide
    have hc : dotSpin bench66 (bench66.drop 49) = (-1) := lag_cert bench66 (bench66.drop 49) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_49]
    decide
  have h_47 : labsEnergyFrom bench66 (bench66.drop 47) = 77 := by
    have hdk : bench66.drop 47 = false :: false :: bench66.drop 49 := by decide
    have hd1 : bench66.drop 48 = false :: bench66.drop 49 := by decide
    have hc : dotSpin bench66 (bench66.drop 48) = (-2) := lag_cert bench66 (bench66.drop 48) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_48]
    decide
  have h_46 : labsEnergyFrom bench66 (bench66.drop 46) = 78 := by
    have hdk : bench66.drop 46 = true :: false :: bench66.drop 48 := by decide
    have hd1 : bench66.drop 47 = false :: bench66.drop 48 := by decide
    have hc : dotSpin bench66 (bench66.drop 47) = (1) := lag_cert bench66 (bench66.drop 47) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_47]
    decide
  have h_45 : labsEnergyFrom bench66 (bench66.drop 45) = 78 := by
    have hdk : bench66.drop 45 = true :: true :: bench66.drop 47 := by decide
    have hd1 : bench66.drop 46 = true :: bench66.drop 47 := by decide
    have hc : dotSpin bench66 (bench66.drop 46) = (0) := lag_cert bench66 (bench66.drop 46) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_46]
    decide
  have h_44 : labsEnergyFrom bench66 (bench66.drop 44) = 79 := by
    have hdk : bench66.drop 44 = false :: true :: bench66.drop 46 := by decide
    have hd1 : bench66.drop 45 = true :: bench66.drop 46 := by decide
    have hc : dotSpin bench66 (bench66.drop 45) = (-1) := lag_cert bench66 (bench66.drop 45) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_45]
    decide
  have h_43 : labsEnergyFrom bench66 (bench66.drop 43) = 79 := by
    have hdk : bench66.drop 43 = true :: false :: bench66.drop 45 := by decide
    have hd1 : bench66.drop 44 = false :: bench66.drop 45 := by decide
    have hc : dotSpin bench66 (bench66.drop 44) = (0) := lag_cert bench66 (bench66.drop 44) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_44]
    decide
  have h_42 : labsEnergyFrom bench66 (bench66.drop 42) = 80 := by
    have hdk : bench66.drop 42 = false :: true :: bench66.drop 44 := by decide
    have hd1 : bench66.drop 43 = true :: bench66.drop 44 := by decide
    have hc : dotSpin bench66 (bench66.drop 43) = (-1) := lag_cert bench66 (bench66.drop 43) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_43]
    decide
  have h_41 : labsEnergyFrom bench66 (bench66.drop 41) = 96 := by
    have hdk : bench66.drop 41 = true :: false :: bench66.drop 43 := by decide
    have hd1 : bench66.drop 42 = false :: bench66.drop 43 := by decide
    have hc : dotSpin bench66 (bench66.drop 42) = (4) := lag_cert bench66 (bench66.drop 42) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_42]
    decide
  have h_40 : labsEnergyFrom bench66 (bench66.drop 40) = 97 := by
    have hdk : bench66.drop 40 = false :: true :: bench66.drop 42 := by decide
    have hd1 : bench66.drop 41 = true :: bench66.drop 42 := by decide
    have hc : dotSpin bench66 (bench66.drop 41) = (-1) := lag_cert bench66 (bench66.drop 41) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_41]
    decide
  have h_39 : labsEnergyFrom bench66 (bench66.drop 39) = 97 := by
    have hdk : bench66.drop 39 = true :: false :: bench66.drop 41 := by decide
    have hd1 : bench66.drop 40 = false :: bench66.drop 41 := by decide
    have hc : dotSpin bench66 (bench66.drop 40) = (0) := lag_cert bench66 (bench66.drop 40) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_40]
    decide
  have h_38 : labsEnergyFrom bench66 (bench66.drop 38) = 98 := by
    have hdk : bench66.drop 38 = false :: true :: bench66.drop 40 := by decide
    have hd1 : bench66.drop 39 = true :: bench66.drop 40 := by decide
    have hc : dotSpin bench66 (bench66.drop 39) = (-1) := lag_cert bench66 (bench66.drop 39) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_39]
    decide
  have h_37 : labsEnergyFrom bench66 (bench66.drop 37) = 114 := by
    have hdk : bench66.drop 37 = true :: false :: bench66.drop 39 := by decide
    have hd1 : bench66.drop 38 = false :: bench66.drop 39 := by decide
    have hc : dotSpin bench66 (bench66.drop 38) = (4) := lag_cert bench66 (bench66.drop 38) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_38]
    decide
  have h_36 : labsEnergyFrom bench66 (bench66.drop 36) = 115 := by
    have hdk : bench66.drop 36 = false :: true :: bench66.drop 38 := by decide
    have hd1 : bench66.drop 37 = true :: bench66.drop 38 := by decide
    have hc : dotSpin bench66 (bench66.drop 37) = (-1) := lag_cert bench66 (bench66.drop 37) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_37]
    decide
  have h_35 : labsEnergyFrom bench66 (bench66.drop 35) = 131 := by
    have hdk : bench66.drop 35 = true :: false :: bench66.drop 37 := by decide
    have hd1 : bench66.drop 36 = false :: bench66.drop 37 := by decide
    have hc : dotSpin bench66 (bench66.drop 36) = (-4) := lag_cert bench66 (bench66.drop 36) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_36]
    decide
  have h_34 : labsEnergyFrom bench66 (bench66.drop 34) = 132 := by
    have hdk : bench66.drop 34 = true :: true :: bench66.drop 36 := by decide
    have hd1 : bench66.drop 35 = true :: bench66.drop 36 := by decide
    have hc : dotSpin bench66 (bench66.drop 35) = (1) := lag_cert bench66 (bench66.drop 35) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_35]
    decide
  have h_33 : labsEnergyFrom bench66 (bench66.drop 33) = 136 := by
    have hdk : bench66.drop 33 = false :: true :: bench66.drop 35 := by decide
    have hd1 : bench66.drop 34 = true :: bench66.drop 35 := by decide
    have hc : dotSpin bench66 (bench66.drop 34) = (-2) := lag_cert bench66 (bench66.drop 34) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_34]
    decide
  have h_32 : labsEnergyFrom bench66 (bench66.drop 32) = 137 := by
    have hdk : bench66.drop 32 = false :: false :: bench66.drop 34 := by decide
    have hd1 : bench66.drop 33 = false :: bench66.drop 34 := by decide
    have hc : dotSpin bench66 (bench66.drop 33) = (-1) := lag_cert bench66 (bench66.drop 33) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_33]
    decide
  have h_31 : labsEnergyFrom bench66 (bench66.drop 31) = 137 := by
    have hdk : bench66.drop 31 = true :: false :: bench66.drop 33 := by decide
    have hd1 : bench66.drop 32 = false :: bench66.drop 33 := by decide
    have hc : dotSpin bench66 (bench66.drop 32) = (0) := lag_cert bench66 (bench66.drop 32) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_32]
    decide
  have h_30 : labsEnergyFrom bench66 (bench66.drop 30) = 138 := by
    have hdk : bench66.drop 30 = true :: true :: bench66.drop 32 := by decide
    have hd1 : bench66.drop 31 = true :: bench66.drop 32 := by decide
    have hc : dotSpin bench66 (bench66.drop 31) = (1) := lag_cert bench66 (bench66.drop 31) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_31]
    decide
  have h_29 : labsEnergyFrom bench66 (bench66.drop 29) = 174 := by
    have hdk : bench66.drop 29 = false :: true :: bench66.drop 31 := by decide
    have hd1 : bench66.drop 30 = true :: bench66.drop 31 := by decide
    have hc : dotSpin bench66 (bench66.drop 30) = (-6) := lag_cert bench66 (bench66.drop 30) (-6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_30]
    decide
  have h_28 : labsEnergyFrom bench66 (bench66.drop 28) = 175 := by
    have hdk : bench66.drop 28 = false :: false :: bench66.drop 30 := by decide
    have hd1 : bench66.drop 29 = false :: bench66.drop 30 := by decide
    have hc : dotSpin bench66 (bench66.drop 29) = (-1) := lag_cert bench66 (bench66.drop 29) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_29]
    decide
  have h_27 : labsEnergyFrom bench66 (bench66.drop 27) = 211 := by
    have hdk : bench66.drop 27 = false :: false :: bench66.drop 29 := by decide
    have hd1 : bench66.drop 28 = false :: bench66.drop 29 := by decide
    have hc : dotSpin bench66 (bench66.drop 28) = (6) := lag_cert bench66 (bench66.drop 28) (6) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_28]
    decide
  have h_26 : labsEnergyFrom bench66 (bench66.drop 26) = 212 := by
    have hdk : bench66.drop 26 = false :: false :: bench66.drop 28 := by decide
    have hd1 : bench66.drop 27 = false :: bench66.drop 28 := by decide
    have hc : dotSpin bench66 (bench66.drop 27) = (-1) := lag_cert bench66 (bench66.drop 27) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_27]
    decide
  have h_25 : labsEnergyFrom bench66 (bench66.drop 25) = 216 := by
    have hdk : bench66.drop 25 = false :: false :: bench66.drop 27 := by decide
    have hd1 : bench66.drop 26 = false :: bench66.drop 27 := by decide
    have hc : dotSpin bench66 (bench66.drop 26) = (-2) := lag_cert bench66 (bench66.drop 26) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_26]
    decide
  have h_24 : labsEnergyFrom bench66 (bench66.drop 24) = 217 := by
    have hdk : bench66.drop 24 = false :: false :: bench66.drop 26 := by decide
    have hd1 : bench66.drop 25 = false :: bench66.drop 26 := by decide
    have hc : dotSpin bench66 (bench66.drop 25) = (-1) := lag_cert bench66 (bench66.drop 25) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_25]
    decide
  have h_23 : labsEnergyFrom bench66 (bench66.drop 23) = 221 := by
    have hdk : bench66.drop 23 = false :: false :: bench66.drop 25 := by decide
    have hd1 : bench66.drop 24 = false :: bench66.drop 25 := by decide
    have hc : dotSpin bench66 (bench66.drop 24) = (2) := lag_cert bench66 (bench66.drop 24) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_24]
    decide
  have h_22 : labsEnergyFrom bench66 (bench66.drop 22) = 222 := by
    have hdk : bench66.drop 22 = false :: false :: bench66.drop 24 := by decide
    have hd1 : bench66.drop 23 = false :: bench66.drop 24 := by decide
    have hc : dotSpin bench66 (bench66.drop 23) = (-1) := lag_cert bench66 (bench66.drop 23) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_23]
    decide
  have h_21 : labsEnergyFrom bench66 (bench66.drop 21) = 226 := by
    have hdk : bench66.drop 21 = false :: false :: bench66.drop 23 := by decide
    have hd1 : bench66.drop 22 = false :: bench66.drop 23 := by decide
    have hc : dotSpin bench66 (bench66.drop 22) = (-2) := lag_cert bench66 (bench66.drop 22) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_22]
    decide
  have h_20 : labsEnergyFrom bench66 (bench66.drop 20) = 227 := by
    have hdk : bench66.drop 20 = false :: false :: bench66.drop 22 := by decide
    have hd1 : bench66.drop 21 = false :: bench66.drop 22 := by decide
    have hc : dotSpin bench66 (bench66.drop 21) = (-1) := lag_cert bench66 (bench66.drop 21) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_21]
    decide
  have h_19 : labsEnergyFrom bench66 (bench66.drop 19) = 231 := by
    have hdk : bench66.drop 19 = false :: false :: bench66.drop 21 := by decide
    have hd1 : bench66.drop 20 = false :: bench66.drop 21 := by decide
    have hc : dotSpin bench66 (bench66.drop 20) = (2) := lag_cert bench66 (bench66.drop 20) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_20]
    decide
  have h_18 : labsEnergyFrom bench66 (bench66.drop 18) = 232 := by
    have hdk : bench66.drop 18 = true :: false :: bench66.drop 20 := by decide
    have hd1 : bench66.drop 19 = false :: bench66.drop 20 := by decide
    have hc : dotSpin bench66 (bench66.drop 19) = (1) := lag_cert bench66 (bench66.drop 19) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_19]
    decide
  have h_17 : labsEnergyFrom bench66 (bench66.drop 17) = 232 := by
    have hdk : bench66.drop 17 = true :: true :: bench66.drop 19 := by decide
    have hd1 : bench66.drop 18 = true :: bench66.drop 19 := by decide
    have hc : dotSpin bench66 (bench66.drop 18) = (0) := lag_cert bench66 (bench66.drop 18) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_18]
    decide
  have h_16 : labsEnergyFrom bench66 (bench66.drop 16) = 233 := by
    have hdk : bench66.drop 16 = false :: true :: bench66.drop 18 := by decide
    have hd1 : bench66.drop 17 = true :: bench66.drop 18 := by decide
    have hc : dotSpin bench66 (bench66.drop 17) = (-1) := lag_cert bench66 (bench66.drop 17) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_17]
    decide
  have h_15 : labsEnergyFrom bench66 (bench66.drop 15) = 237 := by
    have hdk : bench66.drop 15 = false :: false :: bench66.drop 17 := by decide
    have hd1 : bench66.drop 16 = false :: bench66.drop 17 := by decide
    have hc : dotSpin bench66 (bench66.drop 16) = (2) := lag_cert bench66 (bench66.drop 16) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_16]
    decide
  have h_14 : labsEnergyFrom bench66 (bench66.drop 14) = 238 := by
    have hdk : bench66.drop 14 = true :: false :: bench66.drop 16 := by decide
    have hd1 : bench66.drop 15 = false :: bench66.drop 16 := by decide
    have hc : dotSpin bench66 (bench66.drop 15) = (1) := lag_cert bench66 (bench66.drop 15) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_15]
    decide
  have h_13 : labsEnergyFrom bench66 (bench66.drop 13) = 238 := by
    have hdk : bench66.drop 13 = true :: true :: bench66.drop 15 := by decide
    have hd1 : bench66.drop 14 = true :: bench66.drop 15 := by decide
    have hc : dotSpin bench66 (bench66.drop 14) = (0) := lag_cert bench66 (bench66.drop 14) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_14]
    decide
  have h_12 : labsEnergyFrom bench66 (bench66.drop 12) = 239 := by
    have hdk : bench66.drop 12 = false :: true :: bench66.drop 14 := by decide
    have hd1 : bench66.drop 13 = true :: bench66.drop 14 := by decide
    have hc : dotSpin bench66 (bench66.drop 13) = (-1) := lag_cert bench66 (bench66.drop 13) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_13]
    decide
  have h_11 : labsEnergyFrom bench66 (bench66.drop 11) = 239 := by
    have hdk : bench66.drop 11 = true :: false :: bench66.drop 13 := by decide
    have hd1 : bench66.drop 12 = false :: bench66.drop 13 := by decide
    have hc : dotSpin bench66 (bench66.drop 12) = (0) := lag_cert bench66 (bench66.drop 12) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_12]
    decide
  have h_10 : labsEnergyFrom bench66 (bench66.drop 10) = 240 := by
    have hdk : bench66.drop 10 = false :: true :: bench66.drop 12 := by decide
    have hd1 : bench66.drop 11 = true :: bench66.drop 12 := by decide
    have hc : dotSpin bench66 (bench66.drop 11) = (-1) := lag_cert bench66 (bench66.drop 11) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_11]
    decide
  have h_9 : labsEnergyFrom bench66 (bench66.drop 9) = 244 := by
    have hdk : bench66.drop 9 = false :: false :: bench66.drop 11 := by decide
    have hd1 : bench66.drop 10 = false :: bench66.drop 11 := by decide
    have hc : dotSpin bench66 (bench66.drop 10) = (2) := lag_cert bench66 (bench66.drop 10) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_10]
    decide
  have h_8 : labsEnergyFrom bench66 (bench66.drop 8) = 245 := by
    have hdk : bench66.drop 8 = true :: false :: bench66.drop 10 := by decide
    have hd1 : bench66.drop 9 = false :: bench66.drop 10 := by decide
    have hc : dotSpin bench66 (bench66.drop 9) = (1) := lag_cert bench66 (bench66.drop 9) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_9]
    decide
  have h_7 : labsEnergyFrom bench66 (bench66.drop 7) = 249 := by
    have hdk : bench66.drop 7 = false :: true :: bench66.drop 9 := by decide
    have hd1 : bench66.drop 8 = true :: bench66.drop 9 := by decide
    have hc : dotSpin bench66 (bench66.drop 8) = (2) := lag_cert bench66 (bench66.drop 8) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_8]
    decide
  have h_6 : labsEnergyFrom bench66 (bench66.drop 6) = 250 := by
    have hdk : bench66.drop 6 = true :: false :: bench66.drop 8 := by decide
    have hd1 : bench66.drop 7 = false :: bench66.drop 8 := by decide
    have hc : dotSpin bench66 (bench66.drop 7) = (1) := lag_cert bench66 (bench66.drop 7) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_7]
    decide
  have h_5 : labsEnergyFrom bench66 (bench66.drop 5) = 254 := by
    have hdk : bench66.drop 5 = false :: true :: bench66.drop 7 := by decide
    have hd1 : bench66.drop 6 = true :: bench66.drop 7 := by decide
    have hc : dotSpin bench66 (bench66.drop 6) = (2) := lag_cert bench66 (bench66.drop 6) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_6]
    decide
  have h_4 : labsEnergyFrom bench66 (bench66.drop 4) = 255 := by
    have hdk : bench66.drop 4 = false :: false :: bench66.drop 6 := by decide
    have hd1 : bench66.drop 5 = false :: bench66.drop 6 := by decide
    have hc : dotSpin bench66 (bench66.drop 5) = (-1) := lag_cert bench66 (bench66.drop 5) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_5]
    decide
  have h_3 : labsEnergyFrom bench66 (bench66.drop 3) = 255 := by
    have hdk : bench66.drop 3 = true :: false :: bench66.drop 5 := by decide
    have hd1 : bench66.drop 4 = false :: bench66.drop 5 := by decide
    have hc : dotSpin bench66 (bench66.drop 4) = (0) := lag_cert bench66 (bench66.drop 4) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_4]
    decide
  have h_2 : labsEnergyFrom bench66 (bench66.drop 2) = 256 := by
    have hdk : bench66.drop 2 = false :: true :: bench66.drop 4 := by decide
    have hd1 : bench66.drop 3 = true :: bench66.drop 4 := by decide
    have hc : dotSpin bench66 (bench66.drop 3) = (-1) := lag_cert bench66 (bench66.drop 3) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_3]
    decide
  have h_1 : labsEnergyFrom bench66 (bench66.drop 1) = 256 := by
    have hdk : bench66.drop 1 = true :: false :: bench66.drop 3 := by decide
    have hd1 : bench66.drop 2 = false :: bench66.drop 3 := by decide
    have hc : dotSpin bench66 (bench66.drop 2) = (0) := lag_cert bench66 (bench66.drop 2) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_2]
    decide
  have h_0 : labsEnergyFrom bench66 (bench66.drop 0) = 257 := by
    have hdk : bench66.drop 0 = true :: true :: bench66.drop 2 := by decide
    have hd1 : bench66.drop 1 = true :: bench66.drop 2 := by decide
    have hc : dotSpin bench66 (bench66.drop 1) = (1) := lag_cert bench66 (bench66.drop 1) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_1]
    decide
  exact h_0

theorem bench66_verified :
    bench66.length = 66 ∧
    labsEnergy bench66 = 257 := by
  have hlen : bench66.length = 66 := by decide
  have he : labsEnergy bench66 = 257 := bench66_energy_eq
  exact ⟨hlen, he⟩

/-- Benchmark witness for N = 68 (E = 250). -/
def bench68 : List Bool :=
  [
    false, true, false, true, false, true, false, true, false, true, true, true,
    true, false, true, false, false, false, false, true, true, true, true, true,
    true, true, false, false, true, true, true, false, false, true, false, false,
    true, true, true, false, false, true, true, true, true, true, false, true,
    true, true, true, false, true, true, false, true, false, false, true, true,
    false, false, true, false, false, true, false, false
  ]

private theorem bench68_energy_eq : labsEnergy bench68 = 250 := by
  have h_67 : labsEnergyFrom bench68 (bench68.drop 67) = 0 := by decide
  have h_66 : labsEnergyFrom bench68 (bench68.drop 66) = 1 := by
    have hdk : bench68.drop 66 = false :: false :: bench68.drop 68 := by decide
    have hd1 : bench68.drop 67 = false :: bench68.drop 68 := by decide
    have hc : dotSpin bench68 (bench68.drop 67) = (1) := lag_cert bench68 (bench68.drop 67) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_67]
    decide
  have h_65 : labsEnergyFrom bench68 (bench68.drop 65) = 1 := by
    have hdk : bench68.drop 65 = true :: false :: bench68.drop 67 := by decide
    have hd1 : bench68.drop 66 = false :: bench68.drop 67 := by decide
    have hc : dotSpin bench68 (bench68.drop 66) = (0) := lag_cert bench68 (bench68.drop 66) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_66]
    decide
  have h_64 : labsEnergyFrom bench68 (bench68.drop 64) = 2 := by
    have hdk : bench68.drop 64 = false :: true :: bench68.drop 66 := by decide
    have hd1 : bench68.drop 65 = true :: bench68.drop 66 := by decide
    have hc : dotSpin bench68 (bench68.drop 65) = (-1) := lag_cert bench68 (bench68.drop 65) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_65]
    decide
  have h_63 : labsEnergyFrom bench68 (bench68.drop 63) = 6 := by
    have hdk : bench68.drop 63 = false :: false :: bench68.drop 65 := by decide
    have hd1 : bench68.drop 64 = false :: bench68.drop 65 := by decide
    have hc : dotSpin bench68 (bench68.drop 64) = (2) := lag_cert bench68 (bench68.drop 64) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_64]
    decide
  have h_62 : labsEnergyFrom bench68 (bench68.drop 62) = 7 := by
    have hdk : bench68.drop 62 = true :: false :: bench68.drop 64 := by decide
    have hd1 : bench68.drop 63 = false :: bench68.drop 64 := by decide
    have hc : dotSpin bench68 (bench68.drop 63) = (-1) := lag_cert bench68 (bench68.drop 63) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_63]
    decide
  have h_61 : labsEnergyFrom bench68 (bench68.drop 61) = 7 := by
    have hdk : bench68.drop 61 = false :: true :: bench68.drop 63 := by decide
    have hd1 : bench68.drop 62 = true :: bench68.drop 63 := by decide
    have hc : dotSpin bench68 (bench68.drop 62) = (0) := lag_cert bench68 (bench68.drop 62) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_62]
    decide
  have h_60 : labsEnergyFrom bench68 (bench68.drop 60) = 8 := by
    have hdk : bench68.drop 60 = false :: false :: bench68.drop 62 := by decide
    have hd1 : bench68.drop 61 = false :: bench68.drop 62 := by decide
    have hc : dotSpin bench68 (bench68.drop 61) = (1) := lag_cert bench68 (bench68.drop 61) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_61]
    decide
  have h_59 : labsEnergyFrom bench68 (bench68.drop 59) = 8 := by
    have hdk : bench68.drop 59 = true :: false :: bench68.drop 61 := by decide
    have hd1 : bench68.drop 60 = false :: bench68.drop 61 := by decide
    have hc : dotSpin bench68 (bench68.drop 60) = (0) := lag_cert bench68 (bench68.drop 60) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_60]
    decide
  have h_58 : labsEnergyFrom bench68 (bench68.drop 58) = 9 := by
    have hdk : bench68.drop 58 = true :: true :: bench68.drop 60 := by decide
    have hd1 : bench68.drop 59 = true :: bench68.drop 60 := by decide
    have hc : dotSpin bench68 (bench68.drop 59) = (-1) := lag_cert bench68 (bench68.drop 59) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_59]
    decide
  have h_57 : labsEnergyFrom bench68 (bench68.drop 57) = 9 := by
    have hdk : bench68.drop 57 = false :: true :: bench68.drop 59 := by decide
    have hd1 : bench68.drop 58 = true :: bench68.drop 59 := by decide
    have hc : dotSpin bench68 (bench68.drop 58) = (0) := lag_cert bench68 (bench68.drop 58) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_58]
    decide
  have h_56 : labsEnergyFrom bench68 (bench68.drop 56) = 10 := by
    have hdk : bench68.drop 56 = false :: false :: bench68.drop 58 := by decide
    have hd1 : bench68.drop 57 = false :: bench68.drop 58 := by decide
    have hc : dotSpin bench68 (bench68.drop 57) = (-1) := lag_cert bench68 (bench68.drop 57) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_57]
    decide
  have h_55 : labsEnergyFrom bench68 (bench68.drop 55) = 14 := by
    have hdk : bench68.drop 55 = true :: false :: bench68.drop 57 := by decide
    have hd1 : bench68.drop 56 = false :: bench68.drop 57 := by decide
    have hc : dotSpin bench68 (bench68.drop 56) = (-2) := lag_cert bench68 (bench68.drop 56) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_56]
    decide
  have h_54 : labsEnergyFrom bench68 (bench68.drop 54) = 15 := by
    have hdk : bench68.drop 54 = false :: true :: bench68.drop 56 := by decide
    have hd1 : bench68.drop 55 = true :: bench68.drop 56 := by decide
    have hc : dotSpin bench68 (bench68.drop 55) = (-1) := lag_cert bench68 (bench68.drop 55) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_55]
    decide
  have h_53 : labsEnergyFrom bench68 (bench68.drop 53) = 15 := by
    have hdk : bench68.drop 53 = true :: false :: bench68.drop 55 := by decide
    have hd1 : bench68.drop 54 = false :: bench68.drop 55 := by decide
    have hc : dotSpin bench68 (bench68.drop 54) = (0) := lag_cert bench68 (bench68.drop 54) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_54]
    decide
  have h_52 : labsEnergyFrom bench68 (bench68.drop 52) = 24 := by
    have hdk : bench68.drop 52 = true :: true :: bench68.drop 54 := by decide
    have hd1 : bench68.drop 53 = true :: bench68.drop 54 := by decide
    have hc : dotSpin bench68 (bench68.drop 53) = (-3) := lag_cert bench68 (bench68.drop 53) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_53]
    decide
  have h_51 : labsEnergyFrom bench68 (bench68.drop 51) = 24 := by
    have hdk : bench68.drop 51 = false :: true :: bench68.drop 53 := by decide
    have hd1 : bench68.drop 52 = true :: bench68.drop 53 := by decide
    have hc : dotSpin bench68 (bench68.drop 52) = (0) := lag_cert bench68 (bench68.drop 52) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_52]
    decide
  have h_50 : labsEnergyFrom bench68 (bench68.drop 50) = 25 := by
    have hdk : bench68.drop 50 = true :: false :: bench68.drop 52 := by decide
    have hd1 : bench68.drop 51 = false :: bench68.drop 52 := by decide
    have hc : dotSpin bench68 (bench68.drop 51) = (1) := lag_cert bench68 (bench68.drop 51) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_51]
    decide
  have h_49 : labsEnergyFrom bench68 (bench68.drop 49) = 25 := by
    have hdk : bench68.drop 49 = true :: true :: bench68.drop 51 := by decide
    have hd1 : bench68.drop 50 = true :: bench68.drop 51 := by decide
    have hc : dotSpin bench68 (bench68.drop 50) = (0) := lag_cert bench68 (bench68.drop 50) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_50]
    decide
  have h_48 : labsEnergyFrom bench68 (bench68.drop 48) = 26 := by
    have hdk : bench68.drop 48 = true :: true :: bench68.drop 50 := by decide
    have hd1 : bench68.drop 49 = true :: bench68.drop 50 := by decide
    have hc : dotSpin bench68 (bench68.drop 49) = (-1) := lag_cert bench68 (bench68.drop 49) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_49]
    decide
  have h_47 : labsEnergyFrom bench68 (bench68.drop 47) = 42 := by
    have hdk : bench68.drop 47 = true :: true :: bench68.drop 49 := by decide
    have hd1 : bench68.drop 48 = true :: bench68.drop 49 := by decide
    have hc : dotSpin bench68 (bench68.drop 48) = (4) := lag_cert bench68 (bench68.drop 48) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_48]
    decide
  have h_46 : labsEnergyFrom bench68 (bench68.drop 46) = 51 := by
    have hdk : bench68.drop 46 = false :: true :: bench68.drop 48 := by decide
    have hd1 : bench68.drop 47 = true :: bench68.drop 48 := by decide
    have hc : dotSpin bench68 (bench68.drop 47) = (-3) := lag_cert bench68 (bench68.drop 47) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_47]
    decide
  have h_45 : labsEnergyFrom bench68 (bench68.drop 45) = 51 := by
    have hdk : bench68.drop 45 = true :: false :: bench68.drop 47 := by decide
    have hd1 : bench68.drop 46 = false :: bench68.drop 47 := by decide
    have hc : dotSpin bench68 (bench68.drop 46) = (0) := lag_cert bench68 (bench68.drop 46) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_46]
    decide
  have h_44 : labsEnergyFrom bench68 (bench68.drop 44) = 60 := by
    have hdk : bench68.drop 44 = true :: true :: bench68.drop 46 := by decide
    have hd1 : bench68.drop 45 = true :: bench68.drop 46 := by decide
    have hc : dotSpin bench68 (bench68.drop 45) = (-3) := lag_cert bench68 (bench68.drop 45) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_45]
    decide
  have h_43 : labsEnergyFrom bench68 (bench68.drop 43) = 64 := by
    have hdk : bench68.drop 43 = true :: true :: bench68.drop 45 := by decide
    have hd1 : bench68.drop 44 = true :: bench68.drop 45 := by decide
    have hc : dotSpin bench68 (bench68.drop 44) = (-2) := lag_cert bench68 (bench68.drop 44) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_44]
    decide
  have h_42 : labsEnergyFrom bench68 (bench68.drop 42) = 65 := by
    have hdk : bench68.drop 42 = true :: true :: bench68.drop 44 := by decide
    have hd1 : bench68.drop 43 = true :: bench68.drop 44 := by decide
    have hc : dotSpin bench68 (bench68.drop 43) = (-1) := lag_cert bench68 (bench68.drop 43) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_43]
    decide
  have h_41 : labsEnergyFrom bench68 (bench68.drop 41) = 81 := by
    have hdk : bench68.drop 41 = true :: true :: bench68.drop 43 := by decide
    have hd1 : bench68.drop 42 = true :: bench68.drop 43 := by decide
    have hc : dotSpin bench68 (bench68.drop 42) = (-4) := lag_cert bench68 (bench68.drop 42) (-4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_42]
    decide
  have h_40 : labsEnergyFrom bench68 (bench68.drop 40) = 82 := by
    have hdk : bench68.drop 40 = false :: true :: bench68.drop 42 := by decide
    have hd1 : bench68.drop 41 = true :: bench68.drop 42 := by decide
    have hc : dotSpin bench68 (bench68.drop 41) = (-1) := lag_cert bench68 (bench68.drop 41) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_41]
    decide
  have h_39 : labsEnergyFrom bench68 (bench68.drop 39) = 98 := by
    have hdk : bench68.drop 39 = false :: false :: bench68.drop 41 := by decide
    have hd1 : bench68.drop 40 = false :: bench68.drop 41 := by decide
    have hc : dotSpin bench68 (bench68.drop 40) = (4) := lag_cert bench68 (bench68.drop 40) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_40]
    decide
  have h_38 : labsEnergyFrom bench68 (bench68.drop 38) = 99 := by
    have hdk : bench68.drop 38 = true :: false :: bench68.drop 40 := by decide
    have hd1 : bench68.drop 39 = false :: bench68.drop 40 := by decide
    have hc : dotSpin bench68 (bench68.drop 39) = (-1) := lag_cert bench68 (bench68.drop 39) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_39]
    decide
  have h_37 : labsEnergyFrom bench68 (bench68.drop 37) = 115 := by
    have hdk : bench68.drop 37 = true :: true :: bench68.drop 39 := by decide
    have hd1 : bench68.drop 38 = true :: bench68.drop 39 := by decide
    have hc : dotSpin bench68 (bench68.drop 38) = (4) := lag_cert bench68 (bench68.drop 38) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_38]
    decide
  have h_36 : labsEnergyFrom bench68 (bench68.drop 36) = 124 := by
    have hdk : bench68.drop 36 = true :: true :: bench68.drop 38 := by decide
    have hd1 : bench68.drop 37 = true :: bench68.drop 38 := by decide
    have hc : dotSpin bench68 (bench68.drop 37) = (-3) := lag_cert bench68 (bench68.drop 37) (-3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_37]
    decide
  have h_35 : labsEnergyFrom bench68 (bench68.drop 35) = 124 := by
    have hdk : bench68.drop 35 = false :: true :: bench68.drop 37 := by decide
    have hd1 : bench68.drop 36 = true :: bench68.drop 37 := by decide
    have hc : dotSpin bench68 (bench68.drop 36) = (0) := lag_cert bench68 (bench68.drop 36) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_36]
    decide
  have h_34 : labsEnergyFrom bench68 (bench68.drop 34) = 125 := by
    have hdk : bench68.drop 34 = false :: false :: bench68.drop 36 := by decide
    have hd1 : bench68.drop 35 = false :: bench68.drop 36 := by decide
    have hc : dotSpin bench68 (bench68.drop 35) = (1) := lag_cert bench68 (bench68.drop 35) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_35]
    decide
  have h_33 : labsEnergyFrom bench68 (bench68.drop 33) = 125 := by
    have hdk : bench68.drop 33 = true :: false :: bench68.drop 35 := by decide
    have hd1 : bench68.drop 34 = false :: bench68.drop 35 := by decide
    have hc : dotSpin bench68 (bench68.drop 34) = (0) := lag_cert bench68 (bench68.drop 34) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_34]
    decide
  have h_32 : labsEnergyFrom bench68 (bench68.drop 32) = 134 := by
    have hdk : bench68.drop 32 = false :: true :: bench68.drop 34 := by decide
    have hd1 : bench68.drop 33 = true :: bench68.drop 34 := by decide
    have hc : dotSpin bench68 (bench68.drop 33) = (3) := lag_cert bench68 (bench68.drop 33) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_33]
    decide
  have h_31 : labsEnergyFrom bench68 (bench68.drop 31) = 134 := by
    have hdk : bench68.drop 31 = false :: false :: bench68.drop 33 := by decide
    have hd1 : bench68.drop 32 = false :: bench68.drop 33 := by decide
    have hc : dotSpin bench68 (bench68.drop 32) = (0) := lag_cert bench68 (bench68.drop 32) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_32]
    decide
  have h_30 : labsEnergyFrom bench68 (bench68.drop 30) = 135 := by
    have hdk : bench68.drop 30 = true :: false :: bench68.drop 32 := by decide
    have hd1 : bench68.drop 31 = false :: bench68.drop 32 := by decide
    have hc : dotSpin bench68 (bench68.drop 31) = (-1) := lag_cert bench68 (bench68.drop 31) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_31]
    decide
  have h_29 : labsEnergyFrom bench68 (bench68.drop 29) = 135 := by
    have hdk : bench68.drop 29 = true :: true :: bench68.drop 31 := by decide
    have hd1 : bench68.drop 30 = true :: bench68.drop 31 := by decide
    have hc : dotSpin bench68 (bench68.drop 30) = (0) := lag_cert bench68 (bench68.drop 30) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_30]
    decide
  have h_28 : labsEnergyFrom bench68 (bench68.drop 28) = 160 := by
    have hdk : bench68.drop 28 = true :: true :: bench68.drop 30 := by decide
    have hd1 : bench68.drop 29 = true :: bench68.drop 30 := by decide
    have hc : dotSpin bench68 (bench68.drop 29) = (5) := lag_cert bench68 (bench68.drop 29) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_29]
    decide
  have h_27 : labsEnergyFrom bench68 (bench68.drop 27) = 160 := by
    have hdk : bench68.drop 27 = false :: true :: bench68.drop 29 := by decide
    have hd1 : bench68.drop 28 = true :: bench68.drop 29 := by decide
    have hc : dotSpin bench68 (bench68.drop 28) = (0) := lag_cert bench68 (bench68.drop 28) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_28]
    decide
  have h_26 : labsEnergyFrom bench68 (bench68.drop 26) = 161 := by
    have hdk : bench68.drop 26 = false :: false :: bench68.drop 28 := by decide
    have hd1 : bench68.drop 27 = false :: bench68.drop 28 := by decide
    have hc : dotSpin bench68 (bench68.drop 27) = (1) := lag_cert bench68 (bench68.drop 27) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_27]
    decide
  have h_25 : labsEnergyFrom bench68 (bench68.drop 25) = 161 := by
    have hdk : bench68.drop 25 = true :: false :: bench68.drop 27 := by decide
    have hd1 : bench68.drop 26 = false :: bench68.drop 27 := by decide
    have hc : dotSpin bench68 (bench68.drop 26) = (0) := lag_cert bench68 (bench68.drop 26) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_26]
    decide
  have h_24 : labsEnergyFrom bench68 (bench68.drop 24) = 162 := by
    have hdk : bench68.drop 24 = true :: true :: bench68.drop 26 := by decide
    have hd1 : bench68.drop 25 = true :: bench68.drop 26 := by decide
    have hc : dotSpin bench68 (bench68.drop 25) = (1) := lag_cert bench68 (bench68.drop 25) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_25]
    decide
  have h_23 : labsEnergyFrom bench68 (bench68.drop 23) = 166 := by
    have hdk : bench68.drop 23 = true :: true :: bench68.drop 25 := by decide
    have hd1 : bench68.drop 24 = true :: bench68.drop 25 := by decide
    have hc : dotSpin bench68 (bench68.drop 24) = (2) := lag_cert bench68 (bench68.drop 24) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_24]
    decide
  have h_22 : labsEnergyFrom bench68 (bench68.drop 22) = 167 := by
    have hdk : bench68.drop 22 = true :: true :: bench68.drop 24 := by decide
    have hd1 : bench68.drop 23 = true :: bench68.drop 24 := by decide
    have hc : dotSpin bench68 (bench68.drop 23) = (-1) := lag_cert bench68 (bench68.drop 23) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_23]
    decide
  have h_21 : labsEnergyFrom bench68 (bench68.drop 21) = 183 := by
    have hdk : bench68.drop 21 = true :: true :: bench68.drop 23 := by decide
    have hd1 : bench68.drop 22 = true :: bench68.drop 23 := by decide
    have hc : dotSpin bench68 (bench68.drop 22) = (4) := lag_cert bench68 (bench68.drop 22) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_22]
    decide
  have h_20 : labsEnergyFrom bench68 (bench68.drop 20) = 184 := by
    have hdk : bench68.drop 20 = true :: true :: bench68.drop 22 := by decide
    have hd1 : bench68.drop 21 = true :: bench68.drop 22 := by decide
    have hc : dotSpin bench68 (bench68.drop 21) = (-1) := lag_cert bench68 (bench68.drop 21) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_21]
    decide
  have h_19 : labsEnergyFrom bench68 (bench68.drop 19) = 184 := by
    have hdk : bench68.drop 19 = true :: true :: bench68.drop 21 := by decide
    have hd1 : bench68.drop 20 = true :: bench68.drop 21 := by decide
    have hc : dotSpin bench68 (bench68.drop 20) = (0) := lag_cert bench68 (bench68.drop 20) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_20]
    decide
  have h_18 : labsEnergyFrom bench68 (bench68.drop 18) = 185 := by
    have hdk : bench68.drop 18 = false :: true :: bench68.drop 20 := by decide
    have hd1 : bench68.drop 19 = true :: bench68.drop 20 := by decide
    have hc : dotSpin bench68 (bench68.drop 19) = (1) := lag_cert bench68 (bench68.drop 19) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_19]
    decide
  have h_17 : labsEnergyFrom bench68 (bench68.drop 17) = 185 := by
    have hdk : bench68.drop 17 = false :: false :: bench68.drop 19 := by decide
    have hd1 : bench68.drop 18 = false :: bench68.drop 19 := by decide
    have hc : dotSpin bench68 (bench68.drop 18) = (0) := lag_cert bench68 (bench68.drop 18) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_18]
    decide
  have h_16 : labsEnergyFrom bench68 (bench68.drop 16) = 194 := by
    have hdk : bench68.drop 16 = false :: false :: bench68.drop 18 := by decide
    have hd1 : bench68.drop 17 = false :: bench68.drop 18 := by decide
    have hc : dotSpin bench68 (bench68.drop 17) = (3) := lag_cert bench68 (bench68.drop 17) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_17]
    decide
  have h_15 : labsEnergyFrom bench68 (bench68.drop 15) = 194 := by
    have hdk : bench68.drop 15 = false :: false :: bench68.drop 17 := by decide
    have hd1 : bench68.drop 16 = false :: bench68.drop 17 := by decide
    have hc : dotSpin bench68 (bench68.drop 16) = (0) := lag_cert bench68 (bench68.drop 16) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_16]
    decide
  have h_14 : labsEnergyFrom bench68 (bench68.drop 14) = 195 := by
    have hdk : bench68.drop 14 = true :: false :: bench68.drop 16 := by decide
    have hd1 : bench68.drop 15 = false :: bench68.drop 16 := by decide
    have hc : dotSpin bench68 (bench68.drop 15) = (-1) := lag_cert bench68 (bench68.drop 15) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_15]
    decide
  have h_13 : labsEnergyFrom bench68 (bench68.drop 13) = 211 := by
    have hdk : bench68.drop 13 = false :: true :: bench68.drop 15 := by decide
    have hd1 : bench68.drop 14 = true :: bench68.drop 15 := by decide
    have hc : dotSpin bench68 (bench68.drop 14) = (4) := lag_cert bench68 (bench68.drop 14) (4) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_14]
    decide
  have h_12 : labsEnergyFrom bench68 (bench68.drop 12) = 212 := by
    have hdk : bench68.drop 12 = true :: false :: bench68.drop 14 := by decide
    have hd1 : bench68.drop 13 = false :: bench68.drop 14 := by decide
    have hc : dotSpin bench68 (bench68.drop 13) = (1) := lag_cert bench68 (bench68.drop 13) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_13]
    decide
  have h_11 : labsEnergyFrom bench68 (bench68.drop 11) = 216 := by
    have hdk : bench68.drop 11 = true :: true :: bench68.drop 13 := by decide
    have hd1 : bench68.drop 12 = true :: bench68.drop 13 := by decide
    have hc : dotSpin bench68 (bench68.drop 12) = (-2) := lag_cert bench68 (bench68.drop 12) (-2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_12]
    decide
  have h_10 : labsEnergyFrom bench68 (bench68.drop 10) = 217 := by
    have hdk : bench68.drop 10 = true :: true :: bench68.drop 12 := by decide
    have hd1 : bench68.drop 11 = true :: bench68.drop 12 := by decide
    have hc : dotSpin bench68 (bench68.drop 11) = (1) := lag_cert bench68 (bench68.drop 11) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_11]
    decide
  have h_9 : labsEnergyFrom bench68 (bench68.drop 9) = 217 := by
    have hdk : bench68.drop 9 = true :: true :: bench68.drop 11 := by decide
    have hd1 : bench68.drop 10 = true :: bench68.drop 11 := by decide
    have hc : dotSpin bench68 (bench68.drop 10) = (0) := lag_cert bench68 (bench68.drop 10) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_10]
    decide
  have h_8 : labsEnergyFrom bench68 (bench68.drop 8) = 242 := by
    have hdk : bench68.drop 8 = false :: true :: bench68.drop 10 := by decide
    have hd1 : bench68.drop 9 = true :: bench68.drop 10 := by decide
    have hc : dotSpin bench68 (bench68.drop 9) = (5) := lag_cert bench68 (bench68.drop 9) (5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_9]
    decide
  have h_7 : labsEnergyFrom bench68 (bench68.drop 7) = 242 := by
    have hdk : bench68.drop 7 = true :: false :: bench68.drop 9 := by decide
    have hd1 : bench68.drop 8 = false :: bench68.drop 9 := by decide
    have hc : dotSpin bench68 (bench68.drop 8) = (0) := lag_cert bench68 (bench68.drop 8) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_8]
    decide
  have h_6 : labsEnergyFrom bench68 (bench68.drop 6) = 243 := by
    have hdk : bench68.drop 6 = false :: true :: bench68.drop 8 := by decide
    have hd1 : bench68.drop 7 = true :: bench68.drop 8 := by decide
    have hc : dotSpin bench68 (bench68.drop 7) = (-1) := lag_cert bench68 (bench68.drop 7) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_7]
    decide
  have h_5 : labsEnergyFrom bench68 (bench68.drop 5) = 243 := by
    have hdk : bench68.drop 5 = true :: false :: bench68.drop 7 := by decide
    have hd1 : bench68.drop 6 = false :: bench68.drop 7 := by decide
    have hc : dotSpin bench68 (bench68.drop 6) = (0) := lag_cert bench68 (bench68.drop 6) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_6]
    decide
  have h_4 : labsEnergyFrom bench68 (bench68.drop 4) = 244 := by
    have hdk : bench68.drop 4 = false :: true :: bench68.drop 6 := by decide
    have hd1 : bench68.drop 5 = true :: bench68.drop 6 := by decide
    have hc : dotSpin bench68 (bench68.drop 5) = (1) := lag_cert bench68 (bench68.drop 5) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_5]
    decide
  have h_3 : labsEnergyFrom bench68 (bench68.drop 3) = 248 := by
    have hdk : bench68.drop 3 = true :: false :: bench68.drop 5 := by decide
    have hd1 : bench68.drop 4 = false :: bench68.drop 5 := by decide
    have hc : dotSpin bench68 (bench68.drop 4) = (2) := lag_cert bench68 (bench68.drop 4) (2) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_4]
    decide
  have h_2 : labsEnergyFrom bench68 (bench68.drop 2) = 249 := by
    have hdk : bench68.drop 2 = false :: true :: bench68.drop 4 := by decide
    have hd1 : bench68.drop 3 = true :: bench68.drop 4 := by decide
    have hc : dotSpin bench68 (bench68.drop 3) = (1) := lag_cert bench68 (bench68.drop 3) (1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_3]
    decide
  have h_1 : labsEnergyFrom bench68 (bench68.drop 1) = 249 := by
    have hdk : bench68.drop 1 = true :: false :: bench68.drop 3 := by decide
    have hd1 : bench68.drop 2 = false :: bench68.drop 3 := by decide
    have hc : dotSpin bench68 (bench68.drop 2) = (0) := lag_cert bench68 (bench68.drop 2) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_2]
    decide
  have h_0 : labsEnergyFrom bench68 (bench68.drop 0) = 250 := by
    have hdk : bench68.drop 0 = false :: true :: bench68.drop 2 := by decide
    have hd1 : bench68.drop 1 = true :: bench68.drop 2 := by decide
    have hc : dotSpin bench68 (bench68.drop 1) = (-1) := lag_cert bench68 (bench68.drop 1) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_1]
    decide
  exact h_0

theorem bench68_verified :
    bench68.length = 68 ∧
    labsEnergy bench68 = 250 := by
  have hlen : bench68.length = 68 := by decide
  have he : labsEnergy bench68 = 250 := bench68_energy_eq
  exact ⟨hlen, he⟩

/-- Benchmark witness for N = 119 (E = 835). -/
def skew119 : List Bool :=
  [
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

private theorem skew119_energy_eq : labsEnergy skew119 = 835 := by
  have h_118 : labsEnergyFrom skew119 (skew119.drop 118) = 0 := by decide
  have h_117 : labsEnergyFrom skew119 (skew119.drop 117) = 1 := by
    have hdk : skew119.drop 117 = true :: true :: skew119.drop 119 := by decide
    have hd1 : skew119.drop 118 = true :: skew119.drop 119 := by decide
    have hc : dotSpin skew119 (skew119.drop 118) = (-1) := lag_cert skew119 (skew119.drop 118) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_118]
    decide
  have h_116 : labsEnergyFrom skew119 (skew119.drop 116) = 1 := by
    have hdk : skew119.drop 116 = true :: true :: skew119.drop 118 := by decide
    have hd1 : skew119.drop 117 = true :: skew119.drop 118 := by decide
    have hc : dotSpin skew119 (skew119.drop 117) = (0) := lag_cert skew119 (skew119.drop 117) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_117]
    decide
  have h_115 : labsEnergyFrom skew119 (skew119.drop 115) = 2 := by
    have hdk : skew119.drop 115 = false :: true :: skew119.drop 117 := by decide
    have hd1 : skew119.drop 116 = true :: skew119.drop 117 := by decide
    have hc : dotSpin skew119 (skew119.drop 116) = (-1) := lag_cert skew119 (skew119.drop 116) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_116]
    decide
  have h_114 : labsEnergyFrom skew119 (skew119.drop 114) = 2 := by
    have hdk : skew119.drop 114 = true :: false :: skew119.drop 116 := by decide
    have hd1 : skew119.drop 115 = false :: skew119.drop 116 := by decide
    have hc : dotSpin skew119 (skew119.drop 115) = (0) := lag_cert skew119 (skew119.drop 115) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_115]
    decide
  have h_113 : labsEnergyFrom skew119 (skew119.drop 113) = 27 := by
    have hdk : skew119.drop 113 = true :: true :: skew119.drop 115 := by decide
    have hd1 : skew119.drop 114 = true :: skew119.drop 115 := by decide
    have hc : dotSpin skew119 (skew119.drop 114) = (-5) := lag_cert skew119 (skew119.drop 114) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_114]
    decide
  have h_112 : labsEnergyFrom skew119 (skew119.drop 112) = 27 := by
    have hdk : skew119.drop 112 = false :: true :: skew119.drop 114 := by decide
    have hd1 : skew119.drop 113 = true :: skew119.drop 114 := by decide
    have hc : dotSpin skew119 (skew119.drop 113) = (0) := lag_cert skew119 (skew119.drop 113) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_113]
    decide
  have h_111 : labsEnergyFrom skew119 (skew119.drop 111) = 36 := by
    have hdk : skew119.drop 111 = true :: false :: skew119.drop 113 := by decide
    have hd1 : skew119.drop 112 = false :: skew119.drop 113 := by decide
    have hc : dotSpin skew119 (skew119.drop 112) = (3) := lag_cert skew119 (skew119.drop 112) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_112]
    decide
  have h_110 : labsEnergyFrom skew119 (skew119.drop 110) = 36 := by
    have hdk : skew119.drop 110 = true :: true :: skew119.drop 112 := by decide
    have hd1 : skew119.drop 111 = true :: skew119.drop 112 := by decide
    have hc : dotSpin skew119 (skew119.drop 111) = (0) := lag_cert skew119 (skew119.drop 111) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_111]
    decide
  have h_109 : labsEnergyFrom skew119 (skew119.drop 109) = 37 := by
    have hdk : skew119.drop 109 = true :: true :: skew119.drop 111 := by decide
    have hd1 : skew119.drop 110 = true :: skew119.drop 111 := by decide
    have hc : dotSpin skew119 (skew119.drop 110) = (-1) := lag_cert skew119 (skew119.drop 110) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_110]
    decide
  have h_108 : labsEnergyFrom skew119 (skew119.drop 108) = 37 := by
    have hdk : skew119.drop 108 = true :: true :: skew119.drop 110 := by decide
    have hd1 : skew119.drop 109 = true :: skew119.drop 110 := by decide
    have hc : dotSpin skew119 (skew119.drop 109) = (0) := lag_cert skew119 (skew119.drop 109) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_109]
    decide
  have h_107 : labsEnergyFrom skew119 (skew119.drop 107) = 38 := by
    have hdk : skew119.drop 107 = true :: true :: skew119.drop 109 := by decide
    have hd1 : skew119.drop 108 = true :: skew119.drop 109 := by decide
    have hc : dotSpin skew119 (skew119.drop 108) = (-1) := lag_cert skew119 (skew119.drop 108) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_108]
    decide
  have h_106 : labsEnergyFrom skew119 (skew119.drop 106) = 38 := by
    have hdk : skew119.drop 106 = true :: true :: skew119.drop 108 := by decide
    have hd1 : skew119.drop 107 = true :: skew119.drop 108 := by decide
    have hc : dotSpin skew119 (skew119.drop 107) = (0) := lag_cert skew119 (skew119.drop 107) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_107]
    decide
  have h_105 : labsEnergyFrom skew119 (skew119.drop 105) = 63 := by
    have hdk : skew119.drop 105 = false :: true :: skew119.drop 107 := by decide
    have hd1 : skew119.drop 106 = true :: skew119.drop 107 := by decide
    have hc : dotSpin skew119 (skew119.drop 106) = (-5) := lag_cert skew119 (skew119.drop 106) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_106]
    decide
  have h_104 : labsEnergyFrom skew119 (skew119.drop 104) = 63 := by
    have hdk : skew119.drop 104 = true :: false :: skew119.drop 106 := by decide
    have hd1 : skew119.drop 105 = false :: skew119.drop 106 := by decide
    have hc : dotSpin skew119 (skew119.drop 105) = (0) := lag_cert skew119 (skew119.drop 105) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_105]
    decide
  have h_103 : labsEnergyFrom skew119 (skew119.drop 103) = 88 := by
    have hdk : skew119.drop 103 = true :: true :: skew119.drop 105 := by decide
    have hd1 : skew119.drop 104 = true :: skew119.drop 105 := by decide
    have hc : dotSpin skew119 (skew119.drop 104) = (-5) := lag_cert skew119 (skew119.drop 104) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_104]
    decide
  have h_102 : labsEnergyFrom skew119 (skew119.drop 102) = 88 := by
    have hdk : skew119.drop 102 = true :: true :: skew119.drop 104 := by decide
    have hd1 : skew119.drop 103 = true :: skew119.drop 104 := by decide
    have hc : dotSpin skew119 (skew119.drop 103) = (0) := lag_cert skew119 (skew119.drop 103) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_103]
    decide
  have h_101 : labsEnergyFrom skew119 (skew119.drop 101) = 97 := by
    have hdk : skew119.drop 101 = true :: true :: skew119.drop 103 := by decide
    have hd1 : skew119.drop 102 = true :: skew119.drop 103 := by decide
    have hc : dotSpin skew119 (skew119.drop 102) = (3) := lag_cert skew119 (skew119.drop 102) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_102]
    decide
  have h_100 : labsEnergyFrom skew119 (skew119.drop 100) = 97 := by
    have hdk : skew119.drop 100 = false :: true :: skew119.drop 102 := by decide
    have hd1 : skew119.drop 101 = true :: skew119.drop 102 := by decide
    have hc : dotSpin skew119 (skew119.drop 101) = (0) := lag_cert skew119 (skew119.drop 101) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_101]
    decide
  have h_99 : labsEnergyFrom skew119 (skew119.drop 99) = 98 := by
    have hdk : skew119.drop 99 = true :: false :: skew119.drop 101 := by decide
    have hd1 : skew119.drop 100 = false :: skew119.drop 101 := by decide
    have hc : dotSpin skew119 (skew119.drop 100) = (-1) := lag_cert skew119 (skew119.drop 100) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_100]
    decide
  have h_98 : labsEnergyFrom skew119 (skew119.drop 98) = 98 := by
    have hdk : skew119.drop 98 = true :: true :: skew119.drop 100 := by decide
    have hd1 : skew119.drop 99 = true :: skew119.drop 100 := by decide
    have hc : dotSpin skew119 (skew119.drop 99) = (0) := lag_cert skew119 (skew119.drop 99) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_99]
    decide
  have h_97 : labsEnergyFrom skew119 (skew119.drop 97) = 99 := by
    have hdk : skew119.drop 97 = false :: true :: skew119.drop 99 := by decide
    have hd1 : skew119.drop 98 = true :: skew119.drop 99 := by decide
    have hc : dotSpin skew119 (skew119.drop 98) = (-1) := lag_cert skew119 (skew119.drop 98) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_98]
    decide
  have h_96 : labsEnergyFrom skew119 (skew119.drop 96) = 99 := by
    have hdk : skew119.drop 96 = true :: false :: skew119.drop 98 := by decide
    have hd1 : skew119.drop 97 = false :: skew119.drop 98 := by decide
    have hc : dotSpin skew119 (skew119.drop 97) = (0) := lag_cert skew119 (skew119.drop 97) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_97]
    decide
  have h_95 : labsEnergyFrom skew119 (skew119.drop 95) = 124 := by
    have hdk : skew119.drop 95 = true :: true :: skew119.drop 97 := by decide
    have hd1 : skew119.drop 96 = true :: skew119.drop 97 := by decide
    have hc : dotSpin skew119 (skew119.drop 96) = (-5) := lag_cert skew119 (skew119.drop 96) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_96]
    decide
  have h_94 : labsEnergyFrom skew119 (skew119.drop 94) = 124 := by
    have hdk : skew119.drop 94 = false :: true :: skew119.drop 96 := by decide
    have hd1 : skew119.drop 95 = true :: skew119.drop 96 := by decide
    have hc : dotSpin skew119 (skew119.drop 95) = (0) := lag_cert skew119 (skew119.drop 95) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_95]
    decide
  have h_93 : labsEnergyFrom skew119 (skew119.drop 93) = 125 := by
    have hdk : skew119.drop 93 = false :: false :: skew119.drop 95 := by decide
    have hd1 : skew119.drop 94 = false :: skew119.drop 95 := by decide
    have hc : dotSpin skew119 (skew119.drop 94) = (-1) := lag_cert skew119 (skew119.drop 94) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_94]
    decide
  have h_92 : labsEnergyFrom skew119 (skew119.drop 92) = 125 := by
    have hdk : skew119.drop 92 = true :: false :: skew119.drop 94 := by decide
    have hd1 : skew119.drop 93 = false :: skew119.drop 94 := by decide
    have hc : dotSpin skew119 (skew119.drop 93) = (0) := lag_cert skew119 (skew119.drop 93) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_93]
    decide
  have h_91 : labsEnergyFrom skew119 (skew119.drop 91) = 126 := by
    have hdk : skew119.drop 91 = false :: true :: skew119.drop 93 := by decide
    have hd1 : skew119.drop 92 = true :: skew119.drop 93 := by decide
    have hc : dotSpin skew119 (skew119.drop 92) = (-1) := lag_cert skew119 (skew119.drop 92) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_92]
    decide
  have h_90 : labsEnergyFrom skew119 (skew119.drop 90) = 126 := by
    have hdk : skew119.drop 90 = false :: false :: skew119.drop 92 := by decide
    have hd1 : skew119.drop 91 = false :: skew119.drop 92 := by decide
    have hc : dotSpin skew119 (skew119.drop 91) = (0) := lag_cert skew119 (skew119.drop 91) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_91]
    decide
  have h_89 : labsEnergyFrom skew119 (skew119.drop 89) = 135 := by
    have hdk : skew119.drop 89 = true :: false :: skew119.drop 91 := by decide
    have hd1 : skew119.drop 90 = false :: skew119.drop 91 := by decide
    have hc : dotSpin skew119 (skew119.drop 90) = (3) := lag_cert skew119 (skew119.drop 90) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_90]
    decide
  have h_88 : labsEnergyFrom skew119 (skew119.drop 88) = 135 := by
    have hdk : skew119.drop 88 = true :: true :: skew119.drop 90 := by decide
    have hd1 : skew119.drop 89 = true :: skew119.drop 90 := by decide
    have hc : dotSpin skew119 (skew119.drop 89) = (0) := lag_cert skew119 (skew119.drop 89) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_89]
    decide
  have h_87 : labsEnergyFrom skew119 (skew119.drop 87) = 160 := by
    have hdk : skew119.drop 87 = true :: true :: skew119.drop 89 := by decide
    have hd1 : skew119.drop 88 = true :: skew119.drop 89 := by decide
    have hc : dotSpin skew119 (skew119.drop 88) = (-5) := lag_cert skew119 (skew119.drop 88) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_88]
    decide
  have h_86 : labsEnergyFrom skew119 (skew119.drop 86) = 160 := by
    have hdk : skew119.drop 86 = false :: true :: skew119.drop 88 := by decide
    have hd1 : skew119.drop 87 = true :: skew119.drop 88 := by decide
    have hc : dotSpin skew119 (skew119.drop 87) = (0) := lag_cert skew119 (skew119.drop 87) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_87]
    decide
  have h_85 : labsEnergyFrom skew119 (skew119.drop 85) = 161 := by
    have hdk : skew119.drop 85 = false :: false :: skew119.drop 87 := by decide
    have hd1 : skew119.drop 86 = false :: skew119.drop 87 := by decide
    have hc : dotSpin skew119 (skew119.drop 86) = (-1) := lag_cert skew119 (skew119.drop 86) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_86]
    decide
  have h_84 : labsEnergyFrom skew119 (skew119.drop 84) = 161 := by
    have hdk : skew119.drop 84 = false :: false :: skew119.drop 86 := by decide
    have hd1 : skew119.drop 85 = false :: skew119.drop 86 := by decide
    have hc : dotSpin skew119 (skew119.drop 85) = (0) := lag_cert skew119 (skew119.drop 85) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_85]
    decide
  have h_83 : labsEnergyFrom skew119 (skew119.drop 83) = 162 := by
    have hdk : skew119.drop 83 = false :: false :: skew119.drop 85 := by decide
    have hd1 : skew119.drop 84 = false :: skew119.drop 85 := by decide
    have hc : dotSpin skew119 (skew119.drop 84) = (-1) := lag_cert skew119 (skew119.drop 84) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_84]
    decide
  have h_82 : labsEnergyFrom skew119 (skew119.drop 82) = 162 := by
    have hdk : skew119.drop 82 = true :: false :: skew119.drop 84 := by decide
    have hd1 : skew119.drop 83 = false :: skew119.drop 84 := by decide
    have hc : dotSpin skew119 (skew119.drop 83) = (0) := lag_cert skew119 (skew119.drop 83) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_83]
    decide
  have h_81 : labsEnergyFrom skew119 (skew119.drop 81) = 163 := by
    have hdk : skew119.drop 81 = false :: true :: skew119.drop 83 := by decide
    have hd1 : skew119.drop 82 = true :: skew119.drop 83 := by decide
    have hc : dotSpin skew119 (skew119.drop 82) = (-1) := lag_cert skew119 (skew119.drop 82) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_82]
    decide
  have h_80 : labsEnergyFrom skew119 (skew119.drop 80) = 163 := by
    have hdk : skew119.drop 80 = true :: false :: skew119.drop 82 := by decide
    have hd1 : skew119.drop 81 = false :: skew119.drop 82 := by decide
    have hc : dotSpin skew119 (skew119.drop 81) = (0) := lag_cert skew119 (skew119.drop 81) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_81]
    decide
  have h_79 : labsEnergyFrom skew119 (skew119.drop 79) = 164 := by
    have hdk : skew119.drop 79 = false :: true :: skew119.drop 81 := by decide
    have hd1 : skew119.drop 80 = true :: skew119.drop 81 := by decide
    have hc : dotSpin skew119 (skew119.drop 80) = (-1) := lag_cert skew119 (skew119.drop 80) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_80]
    decide
  have h_78 : labsEnergyFrom skew119 (skew119.drop 78) = 164 := by
    have hdk : skew119.drop 78 = false :: false :: skew119.drop 80 := by decide
    have hd1 : skew119.drop 79 = false :: skew119.drop 80 := by decide
    have hc : dotSpin skew119 (skew119.drop 79) = (0) := lag_cert skew119 (skew119.drop 79) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_79]
    decide
  have h_77 : labsEnergyFrom skew119 (skew119.drop 77) = 165 := by
    have hdk : skew119.drop 77 = true :: false :: skew119.drop 79 := by decide
    have hd1 : skew119.drop 78 = false :: skew119.drop 79 := by decide
    have hc : dotSpin skew119 (skew119.drop 78) = (-1) := lag_cert skew119 (skew119.drop 78) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_78]
    decide
  have h_76 : labsEnergyFrom skew119 (skew119.drop 76) = 165 := by
    have hdk : skew119.drop 76 = false :: true :: skew119.drop 78 := by decide
    have hd1 : skew119.drop 77 = true :: skew119.drop 78 := by decide
    have hc : dotSpin skew119 (skew119.drop 77) = (0) := lag_cert skew119 (skew119.drop 77) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_77]
    decide
  have h_75 : labsEnergyFrom skew119 (skew119.drop 75) = 166 := by
    have hdk : skew119.drop 75 = true :: false :: skew119.drop 77 := by decide
    have hd1 : skew119.drop 76 = false :: skew119.drop 77 := by decide
    have hc : dotSpin skew119 (skew119.drop 76) = (-1) := lag_cert skew119 (skew119.drop 76) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_76]
    decide
  have h_74 : labsEnergyFrom skew119 (skew119.drop 74) = 166 := by
    have hdk : skew119.drop 74 = false :: true :: skew119.drop 76 := by decide
    have hd1 : skew119.drop 75 = true :: skew119.drop 76 := by decide
    have hc : dotSpin skew119 (skew119.drop 75) = (0) := lag_cert skew119 (skew119.drop 75) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_75]
    decide
  have h_73 : labsEnergyFrom skew119 (skew119.drop 73) = 167 := by
    have hdk : skew119.drop 73 = true :: false :: skew119.drop 75 := by decide
    have hd1 : skew119.drop 74 = false :: skew119.drop 75 := by decide
    have hc : dotSpin skew119 (skew119.drop 74) = (-1) := lag_cert skew119 (skew119.drop 74) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_74]
    decide
  have h_72 : labsEnergyFrom skew119 (skew119.drop 72) = 167 := by
    have hdk : skew119.drop 72 = true :: true :: skew119.drop 74 := by decide
    have hd1 : skew119.drop 73 = true :: skew119.drop 74 := by decide
    have hc : dotSpin skew119 (skew119.drop 73) = (0) := lag_cert skew119 (skew119.drop 73) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_73]
    decide
  have h_71 : labsEnergyFrom skew119 (skew119.drop 71) = 168 := by
    have hdk : skew119.drop 71 = true :: true :: skew119.drop 73 := by decide
    have hd1 : skew119.drop 72 = true :: skew119.drop 73 := by decide
    have hc : dotSpin skew119 (skew119.drop 72) = (-1) := lag_cert skew119 (skew119.drop 72) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_72]
    decide
  have h_70 : labsEnergyFrom skew119 (skew119.drop 70) = 168 := by
    have hdk : skew119.drop 70 = false :: true :: skew119.drop 72 := by decide
    have hd1 : skew119.drop 71 = true :: skew119.drop 72 := by decide
    have hc : dotSpin skew119 (skew119.drop 71) = (0) := lag_cert skew119 (skew119.drop 71) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_71]
    decide
  have h_69 : labsEnergyFrom skew119 (skew119.drop 69) = 217 := by
    have hdk : skew119.drop 69 = true :: false :: skew119.drop 71 := by decide
    have hd1 : skew119.drop 70 = false :: skew119.drop 71 := by decide
    have hc : dotSpin skew119 (skew119.drop 70) = (7) := lag_cert skew119 (skew119.drop 70) (7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_70]
    decide
  have h_68 : labsEnergyFrom skew119 (skew119.drop 68) = 217 := by
    have hdk : skew119.drop 68 = true :: true :: skew119.drop 70 := by decide
    have hd1 : skew119.drop 69 = true :: skew119.drop 70 := by decide
    have hc : dotSpin skew119 (skew119.drop 69) = (0) := lag_cert skew119 (skew119.drop 69) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_69]
    decide
  have h_67 : labsEnergyFrom skew119 (skew119.drop 67) = 218 := by
    have hdk : skew119.drop 67 = true :: true :: skew119.drop 69 := by decide
    have hd1 : skew119.drop 68 = true :: skew119.drop 69 := by decide
    have hc : dotSpin skew119 (skew119.drop 68) = (-1) := lag_cert skew119 (skew119.drop 68) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_68]
    decide
  have h_66 : labsEnergyFrom skew119 (skew119.drop 66) = 218 := by
    have hdk : skew119.drop 66 = true :: true :: skew119.drop 68 := by decide
    have hd1 : skew119.drop 67 = true :: skew119.drop 68 := by decide
    have hc : dotSpin skew119 (skew119.drop 67) = (0) := lag_cert skew119 (skew119.drop 67) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_67]
    decide
  have h_65 : labsEnergyFrom skew119 (skew119.drop 65) = 227 := by
    have hdk : skew119.drop 65 = false :: true :: skew119.drop 67 := by decide
    have hd1 : skew119.drop 66 = true :: skew119.drop 67 := by decide
    have hc : dotSpin skew119 (skew119.drop 66) = (3) := lag_cert skew119 (skew119.drop 66) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_66]
    decide
  have h_64 : labsEnergyFrom skew119 (skew119.drop 64) = 227 := by
    have hdk : skew119.drop 64 = true :: false :: skew119.drop 66 := by decide
    have hd1 : skew119.drop 65 = false :: skew119.drop 66 := by decide
    have hc : dotSpin skew119 (skew119.drop 65) = (0) := lag_cert skew119 (skew119.drop 65) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_65]
    decide
  have h_63 : labsEnergyFrom skew119 (skew119.drop 63) = 236 := by
    have hdk : skew119.drop 63 = false :: true :: skew119.drop 65 := by decide
    have hd1 : skew119.drop 64 = true :: skew119.drop 65 := by decide
    have hc : dotSpin skew119 (skew119.drop 64) = (3) := lag_cert skew119 (skew119.drop 64) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_64]
    decide
  have h_62 : labsEnergyFrom skew119 (skew119.drop 62) = 236 := by
    have hdk : skew119.drop 62 = true :: false :: skew119.drop 64 := by decide
    have hd1 : skew119.drop 63 = false :: skew119.drop 64 := by decide
    have hc : dotSpin skew119 (skew119.drop 63) = (0) := lag_cert skew119 (skew119.drop 63) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_63]
    decide
  have h_61 : labsEnergyFrom skew119 (skew119.drop 61) = 237 := by
    have hdk : skew119.drop 61 = true :: true :: skew119.drop 63 := by decide
    have hd1 : skew119.drop 62 = true :: skew119.drop 63 := by decide
    have hc : dotSpin skew119 (skew119.drop 62) = (-1) := lag_cert skew119 (skew119.drop 62) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_62]
    decide
  have h_60 : labsEnergyFrom skew119 (skew119.drop 60) = 237 := by
    have hdk : skew119.drop 60 = true :: true :: skew119.drop 62 := by decide
    have hd1 : skew119.drop 61 = true :: skew119.drop 62 := by decide
    have hc : dotSpin skew119 (skew119.drop 61) = (0) := lag_cert skew119 (skew119.drop 61) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_61]
    decide
  have h_59 : labsEnergyFrom skew119 (skew119.drop 59) = 246 := by
    have hdk : skew119.drop 59 = false :: true :: skew119.drop 61 := by decide
    have hd1 : skew119.drop 60 = true :: skew119.drop 61 := by decide
    have hc : dotSpin skew119 (skew119.drop 60) = (3) := lag_cert skew119 (skew119.drop 60) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_60]
    decide
  have h_58 : labsEnergyFrom skew119 (skew119.drop 58) = 246 := by
    have hdk : skew119.drop 58 = false :: false :: skew119.drop 60 := by decide
    have hd1 : skew119.drop 59 = false :: skew119.drop 60 := by decide
    have hc : dotSpin skew119 (skew119.drop 59) = (0) := lag_cert skew119 (skew119.drop 59) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_59]
    decide
  have h_57 : labsEnergyFrom skew119 (skew119.drop 57) = 255 := by
    have hdk : skew119.drop 57 = true :: false :: skew119.drop 59 := by decide
    have hd1 : skew119.drop 58 = false :: skew119.drop 59 := by decide
    have hc : dotSpin skew119 (skew119.drop 58) = (3) := lag_cert skew119 (skew119.drop 58) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_58]
    decide
  have h_56 : labsEnergyFrom skew119 (skew119.drop 56) = 255 := by
    have hdk : skew119.drop 56 = false :: true :: skew119.drop 58 := by decide
    have hd1 : skew119.drop 57 = true :: skew119.drop 58 := by decide
    have hc : dotSpin skew119 (skew119.drop 57) = (0) := lag_cert skew119 (skew119.drop 57) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_57]
    decide
  have h_55 : labsEnergyFrom skew119 (skew119.drop 55) = 304 := by
    have hdk : skew119.drop 55 = false :: false :: skew119.drop 57 := by decide
    have hd1 : skew119.drop 56 = false :: skew119.drop 57 := by decide
    have hc : dotSpin skew119 (skew119.drop 56) = (7) := lag_cert skew119 (skew119.drop 56) (7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_56]
    decide
  have h_54 : labsEnergyFrom skew119 (skew119.drop 54) = 304 := by
    have hdk : skew119.drop 54 = false :: false :: skew119.drop 56 := by decide
    have hd1 : skew119.drop 55 = false :: skew119.drop 56 := by decide
    have hc : dotSpin skew119 (skew119.drop 55) = (0) := lag_cert skew119 (skew119.drop 55) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_55]
    decide
  have h_53 : labsEnergyFrom skew119 (skew119.drop 53) = 313 := by
    have hdk : skew119.drop 53 = false :: false :: skew119.drop 55 := by decide
    have hd1 : skew119.drop 54 = false :: skew119.drop 55 := by decide
    have hc : dotSpin skew119 (skew119.drop 54) = (3) := lag_cert skew119 (skew119.drop 54) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_54]
    decide
  have h_52 : labsEnergyFrom skew119 (skew119.drop 52) = 313 := by
    have hdk : skew119.drop 52 = false :: false :: skew119.drop 54 := by decide
    have hd1 : skew119.drop 53 = false :: skew119.drop 54 := by decide
    have hc : dotSpin skew119 (skew119.drop 53) = (0) := lag_cert skew119 (skew119.drop 53) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_53]
    decide
  have h_51 : labsEnergyFrom skew119 (skew119.drop 51) = 338 := by
    have hdk : skew119.drop 51 = true :: false :: skew119.drop 53 := by decide
    have hd1 : skew119.drop 52 = false :: skew119.drop 53 := by decide
    have hc : dotSpin skew119 (skew119.drop 52) = (-5) := lag_cert skew119 (skew119.drop 52) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_52]
    decide
  have h_50 : labsEnergyFrom skew119 (skew119.drop 50) = 338 := by
    have hdk : skew119.drop 50 = false :: true :: skew119.drop 52 := by decide
    have hd1 : skew119.drop 51 = true :: skew119.drop 52 := by decide
    have hc : dotSpin skew119 (skew119.drop 51) = (0) := lag_cert skew119 (skew119.drop 51) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_51]
    decide
  have h_49 : labsEnergyFrom skew119 (skew119.drop 49) = 339 := by
    have hdk : skew119.drop 49 = true :: false :: skew119.drop 51 := by decide
    have hd1 : skew119.drop 50 = false :: skew119.drop 51 := by decide
    have hc : dotSpin skew119 (skew119.drop 50) = (-1) := lag_cert skew119 (skew119.drop 50) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_50]
    decide
  have h_48 : labsEnergyFrom skew119 (skew119.drop 48) = 339 := by
    have hdk : skew119.drop 48 = true :: true :: skew119.drop 50 := by decide
    have hd1 : skew119.drop 49 = true :: skew119.drop 50 := by decide
    have hc : dotSpin skew119 (skew119.drop 49) = (0) := lag_cert skew119 (skew119.drop 49) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_49]
    decide
  have h_47 : labsEnergyFrom skew119 (skew119.drop 47) = 340 := by
    have hdk : skew119.drop 47 = true :: true :: skew119.drop 49 := by decide
    have hd1 : skew119.drop 48 = true :: skew119.drop 49 := by decide
    have hc : dotSpin skew119 (skew119.drop 48) = (-1) := lag_cert skew119 (skew119.drop 48) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_48]
    decide
  have h_46 : labsEnergyFrom skew119 (skew119.drop 46) = 340 := by
    have hdk : skew119.drop 46 = false :: true :: skew119.drop 48 := by decide
    have hd1 : skew119.drop 47 = true :: skew119.drop 48 := by decide
    have hc : dotSpin skew119 (skew119.drop 47) = (0) := lag_cert skew119 (skew119.drop 47) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_47]
    decide
  have h_45 : labsEnergyFrom skew119 (skew119.drop 45) = 341 := by
    have hdk : skew119.drop 45 = true :: false :: skew119.drop 47 := by decide
    have hd1 : skew119.drop 46 = false :: skew119.drop 47 := by decide
    have hc : dotSpin skew119 (skew119.drop 46) = (-1) := lag_cert skew119 (skew119.drop 46) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_46]
    decide
  have h_44 : labsEnergyFrom skew119 (skew119.drop 44) = 341 := by
    have hdk : skew119.drop 44 = true :: true :: skew119.drop 46 := by decide
    have hd1 : skew119.drop 45 = true :: skew119.drop 46 := by decide
    have hc : dotSpin skew119 (skew119.drop 45) = (0) := lag_cert skew119 (skew119.drop 45) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_45]
    decide
  have h_43 : labsEnergyFrom skew119 (skew119.drop 43) = 350 := by
    have hdk : skew119.drop 43 = true :: true :: skew119.drop 45 := by decide
    have hd1 : skew119.drop 44 = true :: skew119.drop 45 := by decide
    have hc : dotSpin skew119 (skew119.drop 44) = (3) := lag_cert skew119 (skew119.drop 44) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_44]
    decide
  have h_42 : labsEnergyFrom skew119 (skew119.drop 42) = 350 := by
    have hdk : skew119.drop 42 = true :: true :: skew119.drop 44 := by decide
    have hd1 : skew119.drop 43 = true :: skew119.drop 44 := by decide
    have hc : dotSpin skew119 (skew119.drop 43) = (0) := lag_cert skew119 (skew119.drop 43) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_43]
    decide
  have h_41 : labsEnergyFrom skew119 (skew119.drop 41) = 399 := by
    have hdk : skew119.drop 41 = true :: true :: skew119.drop 43 := by decide
    have hd1 : skew119.drop 42 = true :: skew119.drop 43 := by decide
    have hc : dotSpin skew119 (skew119.drop 42) = (7) := lag_cert skew119 (skew119.drop 42) (7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_42]
    decide
  have h_40 : labsEnergyFrom skew119 (skew119.drop 40) = 399 := by
    have hdk : skew119.drop 40 = true :: true :: skew119.drop 42 := by decide
    have hd1 : skew119.drop 41 = true :: skew119.drop 42 := by decide
    have hc : dotSpin skew119 (skew119.drop 41) = (0) := lag_cert skew119 (skew119.drop 41) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_41]
    decide
  have h_39 : labsEnergyFrom skew119 (skew119.drop 39) = 408 := by
    have hdk : skew119.drop 39 = false :: true :: skew119.drop 41 := by decide
    have hd1 : skew119.drop 40 = true :: skew119.drop 41 := by decide
    have hc : dotSpin skew119 (skew119.drop 40) = (3) := lag_cert skew119 (skew119.drop 40) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_40]
    decide
  have h_38 : labsEnergyFrom skew119 (skew119.drop 38) = 408 := by
    have hdk : skew119.drop 38 = false :: false :: skew119.drop 40 := by decide
    have hd1 : skew119.drop 39 = false :: skew119.drop 40 := by decide
    have hc : dotSpin skew119 (skew119.drop 39) = (0) := lag_cert skew119 (skew119.drop 39) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_39]
    decide
  have h_37 : labsEnergyFrom skew119 (skew119.drop 37) = 529 := by
    have hdk : skew119.drop 37 = false :: false :: skew119.drop 39 := by decide
    have hd1 : skew119.drop 38 = false :: skew119.drop 39 := by decide
    have hc : dotSpin skew119 (skew119.drop 38) = (11) := lag_cert skew119 (skew119.drop 38) (11) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_38]
    decide
  have h_36 : labsEnergyFrom skew119 (skew119.drop 36) = 529 := by
    have hdk : skew119.drop 36 = false :: false :: skew119.drop 38 := by decide
    have hd1 : skew119.drop 37 = false :: skew119.drop 38 := by decide
    have hc : dotSpin skew119 (skew119.drop 37) = (0) := lag_cert skew119 (skew119.drop 37) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_37]
    decide
  have h_35 : labsEnergyFrom skew119 (skew119.drop 35) = 530 := by
    have hdk : skew119.drop 35 = false :: false :: skew119.drop 37 := by decide
    have hd1 : skew119.drop 36 = false :: skew119.drop 37 := by decide
    have hc : dotSpin skew119 (skew119.drop 36) = (-1) := lag_cert skew119 (skew119.drop 36) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_36]
    decide
  have h_34 : labsEnergyFrom skew119 (skew119.drop 34) = 530 := by
    have hdk : skew119.drop 34 = true :: false :: skew119.drop 36 := by decide
    have hd1 : skew119.drop 35 = false :: skew119.drop 36 := by decide
    have hc : dotSpin skew119 (skew119.drop 35) = (0) := lag_cert skew119 (skew119.drop 35) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_35]
    decide
  have h_33 : labsEnergyFrom skew119 (skew119.drop 33) = 531 := by
    have hdk : skew119.drop 33 = false :: true :: skew119.drop 35 := by decide
    have hd1 : skew119.drop 34 = true :: skew119.drop 35 := by decide
    have hc : dotSpin skew119 (skew119.drop 34) = (-1) := lag_cert skew119 (skew119.drop 34) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_34]
    decide
  have h_32 : labsEnergyFrom skew119 (skew119.drop 32) = 531 := by
    have hdk : skew119.drop 32 = true :: false :: skew119.drop 34 := by decide
    have hd1 : skew119.drop 33 = false :: skew119.drop 34 := by decide
    have hc : dotSpin skew119 (skew119.drop 33) = (0) := lag_cert skew119 (skew119.drop 33) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_33]
    decide
  have h_31 : labsEnergyFrom skew119 (skew119.drop 31) = 532 := by
    have hdk : skew119.drop 31 = true :: true :: skew119.drop 33 := by decide
    have hd1 : skew119.drop 32 = true :: skew119.drop 33 := by decide
    have hc : dotSpin skew119 (skew119.drop 32) = (-1) := lag_cert skew119 (skew119.drop 32) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_32]
    decide
  have h_30 : labsEnergyFrom skew119 (skew119.drop 30) = 532 := by
    have hdk : skew119.drop 30 = false :: true :: skew119.drop 32 := by decide
    have hd1 : skew119.drop 31 = true :: skew119.drop 32 := by decide
    have hc : dotSpin skew119 (skew119.drop 31) = (0) := lag_cert skew119 (skew119.drop 31) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_31]
    decide
  have h_29 : labsEnergyFrom skew119 (skew119.drop 29) = 533 := by
    have hdk : skew119.drop 29 = true :: false :: skew119.drop 31 := by decide
    have hd1 : skew119.drop 30 = false :: skew119.drop 31 := by decide
    have hc : dotSpin skew119 (skew119.drop 30) = (-1) := lag_cert skew119 (skew119.drop 30) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_30]
    decide
  have h_28 : labsEnergyFrom skew119 (skew119.drop 28) = 533 := by
    have hdk : skew119.drop 28 = true :: true :: skew119.drop 30 := by decide
    have hd1 : skew119.drop 29 = true :: skew119.drop 30 := by decide
    have hc : dotSpin skew119 (skew119.drop 29) = (0) := lag_cert skew119 (skew119.drop 29) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_29]
    decide
  have h_27 : labsEnergyFrom skew119 (skew119.drop 27) = 542 := by
    have hdk : skew119.drop 27 = false :: true :: skew119.drop 29 := by decide
    have hd1 : skew119.drop 28 = true :: skew119.drop 29 := by decide
    have hc : dotSpin skew119 (skew119.drop 28) = (3) := lag_cert skew119 (skew119.drop 28) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_28]
    decide
  have h_26 : labsEnergyFrom skew119 (skew119.drop 26) = 542 := by
    have hdk : skew119.drop 26 = false :: false :: skew119.drop 28 := by decide
    have hd1 : skew119.drop 27 = false :: skew119.drop 28 := by decide
    have hc : dotSpin skew119 (skew119.drop 27) = (0) := lag_cert skew119 (skew119.drop 27) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_27]
    decide
  have h_25 : labsEnergyFrom skew119 (skew119.drop 25) = 663 := by
    have hdk : skew119.drop 25 = false :: false :: skew119.drop 27 := by decide
    have hd1 : skew119.drop 26 = false :: skew119.drop 27 := by decide
    have hc : dotSpin skew119 (skew119.drop 26) = (11) := lag_cert skew119 (skew119.drop 26) (11) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_26]
    decide
  have h_24 : labsEnergyFrom skew119 (skew119.drop 24) = 663 := by
    have hdk : skew119.drop 24 = true :: false :: skew119.drop 26 := by decide
    have hd1 : skew119.drop 25 = false :: skew119.drop 26 := by decide
    have hc : dotSpin skew119 (skew119.drop 25) = (0) := lag_cert skew119 (skew119.drop 25) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_25]
    decide
  have h_23 : labsEnergyFrom skew119 (skew119.drop 23) = 664 := by
    have hdk : skew119.drop 23 = true :: true :: skew119.drop 25 := by decide
    have hd1 : skew119.drop 24 = true :: skew119.drop 25 := by decide
    have hc : dotSpin skew119 (skew119.drop 24) = (-1) := lag_cert skew119 (skew119.drop 24) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_24]
    decide
  have h_22 : labsEnergyFrom skew119 (skew119.drop 22) = 664 := by
    have hdk : skew119.drop 22 = false :: true :: skew119.drop 24 := by decide
    have hd1 : skew119.drop 23 = true :: skew119.drop 24 := by decide
    have hc : dotSpin skew119 (skew119.drop 23) = (0) := lag_cert skew119 (skew119.drop 23) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_23]
    decide
  have h_21 : labsEnergyFrom skew119 (skew119.drop 21) = 665 := by
    have hdk : skew119.drop 21 = false :: false :: skew119.drop 23 := by decide
    have hd1 : skew119.drop 22 = false :: skew119.drop 23 := by decide
    have hc : dotSpin skew119 (skew119.drop 22) = (-1) := lag_cert skew119 (skew119.drop 22) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_22]
    decide
  have h_20 : labsEnergyFrom skew119 (skew119.drop 20) = 665 := by
    have hdk : skew119.drop 20 = false :: false :: skew119.drop 22 := by decide
    have hd1 : skew119.drop 21 = false :: skew119.drop 22 := by decide
    have hc : dotSpin skew119 (skew119.drop 21) = (0) := lag_cert skew119 (skew119.drop 21) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_21]
    decide
  have h_19 : labsEnergyFrom skew119 (skew119.drop 19) = 674 := by
    have hdk : skew119.drop 19 = true :: false :: skew119.drop 21 := by decide
    have hd1 : skew119.drop 20 = false :: skew119.drop 21 := by decide
    have hc : dotSpin skew119 (skew119.drop 20) = (3) := lag_cert skew119 (skew119.drop 20) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_20]
    decide
  have h_18 : labsEnergyFrom skew119 (skew119.drop 18) = 674 := by
    have hdk : skew119.drop 18 = true :: true :: skew119.drop 20 := by decide
    have hd1 : skew119.drop 19 = true :: skew119.drop 20 := by decide
    have hc : dotSpin skew119 (skew119.drop 19) = (0) := lag_cert skew119 (skew119.drop 19) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_19]
    decide
  have h_17 : labsEnergyFrom skew119 (skew119.drop 17) = 699 := by
    have hdk : skew119.drop 17 = true :: true :: skew119.drop 19 := by decide
    have hd1 : skew119.drop 18 = true :: skew119.drop 19 := by decide
    have hc : dotSpin skew119 (skew119.drop 18) = (-5) := lag_cert skew119 (skew119.drop 18) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_18]
    decide
  have h_16 : labsEnergyFrom skew119 (skew119.drop 16) = 699 := by
    have hdk : skew119.drop 16 = false :: true :: skew119.drop 18 := by decide
    have hd1 : skew119.drop 17 = true :: skew119.drop 18 := by decide
    have hc : dotSpin skew119 (skew119.drop 17) = (0) := lag_cert skew119 (skew119.drop 17) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_17]
    decide
  have h_15 : labsEnergyFrom skew119 (skew119.drop 15) = 700 := by
    have hdk : skew119.drop 15 = true :: false :: skew119.drop 17 := by decide
    have hd1 : skew119.drop 16 = false :: skew119.drop 17 := by decide
    have hc : dotSpin skew119 (skew119.drop 16) = (-1) := lag_cert skew119 (skew119.drop 16) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_16]
    decide
  have h_14 : labsEnergyFrom skew119 (skew119.drop 14) = 700 := by
    have hdk : skew119.drop 14 = false :: true :: skew119.drop 16 := by decide
    have hd1 : skew119.drop 15 = true :: skew119.drop 16 := by decide
    have hc : dotSpin skew119 (skew119.drop 15) = (0) := lag_cert skew119 (skew119.drop 15) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_15]
    decide
  have h_13 : labsEnergyFrom skew119 (skew119.drop 13) = 725 := by
    have hdk : skew119.drop 13 = false :: false :: skew119.drop 15 := by decide
    have hd1 : skew119.drop 14 = false :: skew119.drop 15 := by decide
    have hc : dotSpin skew119 (skew119.drop 14) = (-5) := lag_cert skew119 (skew119.drop 14) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_14]
    decide
  have h_12 : labsEnergyFrom skew119 (skew119.drop 12) = 725 := by
    have hdk : skew119.drop 12 = false :: false :: skew119.drop 14 := by decide
    have hd1 : skew119.drop 13 = false :: skew119.drop 14 := by decide
    have hc : dotSpin skew119 (skew119.drop 13) = (0) := lag_cert skew119 (skew119.drop 13) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_13]
    decide
  have h_11 : labsEnergyFrom skew119 (skew119.drop 11) = 726 := by
    have hdk : skew119.drop 11 = true :: false :: skew119.drop 13 := by decide
    have hd1 : skew119.drop 12 = false :: skew119.drop 13 := by decide
    have hc : dotSpin skew119 (skew119.drop 12) = (-1) := lag_cert skew119 (skew119.drop 12) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_12]
    decide
  have h_10 : labsEnergyFrom skew119 (skew119.drop 10) = 726 := by
    have hdk : skew119.drop 10 = false :: true :: skew119.drop 12 := by decide
    have hd1 : skew119.drop 11 = true :: skew119.drop 12 := by decide
    have hc : dotSpin skew119 (skew119.drop 11) = (0) := lag_cert skew119 (skew119.drop 11) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_11]
    decide
  have h_9 : labsEnergyFrom skew119 (skew119.drop 9) = 727 := by
    have hdk : skew119.drop 9 = true :: false :: skew119.drop 11 := by decide
    have hd1 : skew119.drop 10 = false :: skew119.drop 11 := by decide
    have hc : dotSpin skew119 (skew119.drop 10) = (-1) := lag_cert skew119 (skew119.drop 10) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_10]
    decide
  have h_8 : labsEnergyFrom skew119 (skew119.drop 8) = 727 := by
    have hdk : skew119.drop 8 = false :: true :: skew119.drop 10 := by decide
    have hd1 : skew119.drop 9 = true :: skew119.drop 10 := by decide
    have hc : dotSpin skew119 (skew119.drop 9) = (0) := lag_cert skew119 (skew119.drop 9) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_9]
    decide
  have h_7 : labsEnergyFrom skew119 (skew119.drop 7) = 728 := by
    have hdk : skew119.drop 7 = true :: false :: skew119.drop 9 := by decide
    have hd1 : skew119.drop 8 = false :: skew119.drop 9 := by decide
    have hc : dotSpin skew119 (skew119.drop 8) = (-1) := lag_cert skew119 (skew119.drop 8) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_8]
    decide
  have h_6 : labsEnergyFrom skew119 (skew119.drop 6) = 728 := by
    have hdk : skew119.drop 6 = true :: true :: skew119.drop 8 := by decide
    have hd1 : skew119.drop 7 = true :: skew119.drop 8 := by decide
    have hc : dotSpin skew119 (skew119.drop 7) = (0) := lag_cert skew119 (skew119.drop 7) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_7]
    decide
  have h_5 : labsEnergyFrom skew119 (skew119.drop 5) = 737 := by
    have hdk : skew119.drop 5 = true :: true :: skew119.drop 7 := by decide
    have hd1 : skew119.drop 6 = true :: skew119.drop 7 := by decide
    have hc : dotSpin skew119 (skew119.drop 6) = (3) := lag_cert skew119 (skew119.drop 6) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_6]
    decide
  have h_4 : labsEnergyFrom skew119 (skew119.drop 4) = 737 := by
    have hdk : skew119.drop 4 = false :: true :: skew119.drop 6 := by decide
    have hd1 : skew119.drop 5 = true :: skew119.drop 6 := by decide
    have hc : dotSpin skew119 (skew119.drop 5) = (0) := lag_cert skew119 (skew119.drop 5) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_5]
    decide
  have h_3 : labsEnergyFrom skew119 (skew119.drop 3) = 786 := by
    have hdk : skew119.drop 3 = false :: false :: skew119.drop 5 := by decide
    have hd1 : skew119.drop 4 = false :: skew119.drop 5 := by decide
    have hc : dotSpin skew119 (skew119.drop 4) = (7) := lag_cert skew119 (skew119.drop 4) (7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_4]
    decide
  have h_2 : labsEnergyFrom skew119 (skew119.drop 2) = 786 := by
    have hdk : skew119.drop 2 = false :: false :: skew119.drop 4 := by decide
    have hd1 : skew119.drop 3 = false :: skew119.drop 4 := by decide
    have hc : dotSpin skew119 (skew119.drop 3) = (0) := lag_cert skew119 (skew119.drop 3) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_3]
    decide
  have h_1 : labsEnergyFrom skew119 (skew119.drop 1) = 835 := by
    have hdk : skew119.drop 1 = true :: false :: skew119.drop 3 := by decide
    have hd1 : skew119.drop 2 = false :: skew119.drop 3 := by decide
    have hc : dotSpin skew119 (skew119.drop 2) = (7) := lag_cert skew119 (skew119.drop 2) (7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_2]
    decide
  have h_0 : labsEnergyFrom skew119 (skew119.drop 0) = 835 := by
    have hdk : skew119.drop 0 = false :: true :: skew119.drop 2 := by decide
    have hd1 : skew119.drop 1 = true :: skew119.drop 2 := by decide
    have hc : dotSpin skew119 (skew119.drop 1) = (0) := lag_cert skew119 (skew119.drop 1) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_1]
    decide
  exact h_0

theorem skew119_verified :
    skew119.length = 119 ∧
    labsEnergy skew119 = 835 ∧
    isSkewSymmetric skew119 = true := by
  have hlen : skew119.length = 119 := by simp [skew119]
  have he : labsEnergy skew119 = 835 := skew119_energy_eq
  have hskew : isSkewSymmetric skew119 = true := by simp [isSkewSymmetric, skew119, checkSkewPairs]
  exact ⟨hlen, he, hskew⟩

/-- Benchmark witness for N = 123 (E = 893). -/
def skew123 : List Bool :=
  [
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

private theorem skew123_energy_eq : labsEnergy skew123 = 893 := by
  have h_122 : labsEnergyFrom skew123 (skew123.drop 122) = 0 := by decide
  have h_121 : labsEnergyFrom skew123 (skew123.drop 121) = 1 := by
    have hdk : skew123.drop 121 = false :: true :: skew123.drop 123 := by decide
    have hd1 : skew123.drop 122 = true :: skew123.drop 123 := by decide
    have hc : dotSpin skew123 (skew123.drop 122) = (-1) := lag_cert skew123 (skew123.drop 122) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_122]
    decide
  have h_120 : labsEnergyFrom skew123 (skew123.drop 120) = 1 := by
    have hdk : skew123.drop 120 = false :: false :: skew123.drop 122 := by decide
    have hd1 : skew123.drop 121 = false :: skew123.drop 122 := by decide
    have hc : dotSpin skew123 (skew123.drop 121) = (0) := lag_cert skew123 (skew123.drop 121) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_121]
    decide
  have h_119 : labsEnergyFrom skew123 (skew123.drop 119) = 10 := by
    have hdk : skew123.drop 119 = true :: false :: skew123.drop 121 := by decide
    have hd1 : skew123.drop 120 = false :: skew123.drop 121 := by decide
    have hc : dotSpin skew123 (skew123.drop 120) = (3) := lag_cert skew123 (skew123.drop 120) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_120]
    decide
  have h_118 : labsEnergyFrom skew123 (skew123.drop 118) = 10 := by
    have hdk : skew123.drop 118 = true :: true :: skew123.drop 120 := by decide
    have hd1 : skew123.drop 119 = true :: skew123.drop 120 := by decide
    have hc : dotSpin skew123 (skew123.drop 119) = (0) := lag_cert skew123 (skew123.drop 119) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_119]
    decide
  have h_117 : labsEnergyFrom skew123 (skew123.drop 117) = 35 := by
    have hdk : skew123.drop 117 = true :: true :: skew123.drop 119 := by decide
    have hd1 : skew123.drop 118 = true :: skew123.drop 119 := by decide
    have hc : dotSpin skew123 (skew123.drop 118) = (-5) := lag_cert skew123 (skew123.drop 118) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_118]
    decide
  have h_116 : labsEnergyFrom skew123 (skew123.drop 116) = 35 := by
    have hdk : skew123.drop 116 = false :: true :: skew123.drop 118 := by decide
    have hd1 : skew123.drop 117 = true :: skew123.drop 118 := by decide
    have hc : dotSpin skew123 (skew123.drop 117) = (0) := lag_cert skew123 (skew123.drop 117) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_117]
    decide
  have h_115 : labsEnergyFrom skew123 (skew123.drop 115) = 44 := by
    have hdk : skew123.drop 115 = false :: false :: skew123.drop 117 := by decide
    have hd1 : skew123.drop 116 = false :: skew123.drop 117 := by decide
    have hc : dotSpin skew123 (skew123.drop 116) = (3) := lag_cert skew123 (skew123.drop 116) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_116]
    decide
  have h_114 : labsEnergyFrom skew123 (skew123.drop 114) = 44 := by
    have hdk : skew123.drop 114 = true :: false :: skew123.drop 116 := by decide
    have hd1 : skew123.drop 115 = false :: skew123.drop 116 := by decide
    have hc : dotSpin skew123 (skew123.drop 115) = (0) := lag_cert skew123 (skew123.drop 115) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_115]
    decide
  have h_113 : labsEnergyFrom skew123 (skew123.drop 113) = 45 := by
    have hdk : skew123.drop 113 = true :: true :: skew123.drop 115 := by decide
    have hd1 : skew123.drop 114 = true :: skew123.drop 115 := by decide
    have hc : dotSpin skew123 (skew123.drop 114) = (-1) := lag_cert skew123 (skew123.drop 114) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_114]
    decide
  have h_112 : labsEnergyFrom skew123 (skew123.drop 112) = 45 := by
    have hdk : skew123.drop 112 = true :: true :: skew123.drop 114 := by decide
    have hd1 : skew123.drop 113 = true :: skew123.drop 114 := by decide
    have hc : dotSpin skew123 (skew123.drop 113) = (0) := lag_cert skew123 (skew123.drop 113) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_113]
    decide
  have h_111 : labsEnergyFrom skew123 (skew123.drop 111) = 46 := by
    have hdk : skew123.drop 111 = true :: true :: skew123.drop 113 := by decide
    have hd1 : skew123.drop 112 = true :: skew123.drop 113 := by decide
    have hc : dotSpin skew123 (skew123.drop 112) = (-1) := lag_cert skew123 (skew123.drop 112) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_112]
    decide
  have h_110 : labsEnergyFrom skew123 (skew123.drop 110) = 46 := by
    have hdk : skew123.drop 110 = false :: true :: skew123.drop 112 := by decide
    have hd1 : skew123.drop 111 = true :: skew123.drop 112 := by decide
    have hc : dotSpin skew123 (skew123.drop 111) = (0) := lag_cert skew123 (skew123.drop 111) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_111]
    decide
  have h_109 : labsEnergyFrom skew123 (skew123.drop 109) = 47 := by
    have hdk : skew123.drop 109 = true :: false :: skew123.drop 111 := by decide
    have hd1 : skew123.drop 110 = false :: skew123.drop 111 := by decide
    have hc : dotSpin skew123 (skew123.drop 110) = (-1) := lag_cert skew123 (skew123.drop 110) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_110]
    decide
  have h_108 : labsEnergyFrom skew123 (skew123.drop 108) = 47 := by
    have hdk : skew123.drop 108 = true :: true :: skew123.drop 110 := by decide
    have hd1 : skew123.drop 109 = true :: skew123.drop 110 := by decide
    have hc : dotSpin skew123 (skew123.drop 109) = (0) := lag_cert skew123 (skew123.drop 109) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_109]
    decide
  have h_107 : labsEnergyFrom skew123 (skew123.drop 107) = 48 := by
    have hdk : skew123.drop 107 = true :: true :: skew123.drop 109 := by decide
    have hd1 : skew123.drop 108 = true :: skew123.drop 109 := by decide
    have hc : dotSpin skew123 (skew123.drop 108) = (-1) := lag_cert skew123 (skew123.drop 108) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_108]
    decide
  have h_106 : labsEnergyFrom skew123 (skew123.drop 106) = 48 := by
    have hdk : skew123.drop 106 = true :: true :: skew123.drop 108 := by decide
    have hd1 : skew123.drop 107 = true :: skew123.drop 108 := by decide
    have hc : dotSpin skew123 (skew123.drop 107) = (0) := lag_cert skew123 (skew123.drop 107) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_107]
    decide
  have h_105 : labsEnergyFrom skew123 (skew123.drop 105) = 57 := by
    have hdk : skew123.drop 105 = false :: true :: skew123.drop 107 := by decide
    have hd1 : skew123.drop 106 = true :: skew123.drop 107 := by decide
    have hc : dotSpin skew123 (skew123.drop 106) = (3) := lag_cert skew123 (skew123.drop 106) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_106]
    decide
  have h_104 : labsEnergyFrom skew123 (skew123.drop 104) = 57 := by
    have hdk : skew123.drop 104 = true :: false :: skew123.drop 106 := by decide
    have hd1 : skew123.drop 105 = false :: skew123.drop 106 := by decide
    have hc : dotSpin skew123 (skew123.drop 105) = (0) := lag_cert skew123 (skew123.drop 105) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_105]
    decide
  have h_103 : labsEnergyFrom skew123 (skew123.drop 103) = 58 := by
    have hdk : skew123.drop 103 = true :: true :: skew123.drop 105 := by decide
    have hd1 : skew123.drop 104 = true :: skew123.drop 105 := by decide
    have hc : dotSpin skew123 (skew123.drop 104) = (-1) := lag_cert skew123 (skew123.drop 104) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_104]
    decide
  have h_102 : labsEnergyFrom skew123 (skew123.drop 102) = 58 := by
    have hdk : skew123.drop 102 = true :: true :: skew123.drop 104 := by decide
    have hd1 : skew123.drop 103 = true :: skew123.drop 104 := by decide
    have hc : dotSpin skew123 (skew123.drop 103) = (0) := lag_cert skew123 (skew123.drop 103) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_103]
    decide
  have h_101 : labsEnergyFrom skew123 (skew123.drop 101) = 59 := by
    have hdk : skew123.drop 101 = true :: true :: skew123.drop 103 := by decide
    have hd1 : skew123.drop 102 = true :: skew123.drop 103 := by decide
    have hc : dotSpin skew123 (skew123.drop 102) = (-1) := lag_cert skew123 (skew123.drop 102) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_102]
    decide
  have h_100 : labsEnergyFrom skew123 (skew123.drop 100) = 59 := by
    have hdk : skew123.drop 100 = false :: true :: skew123.drop 102 := by decide
    have hd1 : skew123.drop 101 = true :: skew123.drop 102 := by decide
    have hc : dotSpin skew123 (skew123.drop 101) = (0) := lag_cert skew123 (skew123.drop 101) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_101]
    decide
  have h_99 : labsEnergyFrom skew123 (skew123.drop 99) = 68 := by
    have hdk : skew123.drop 99 = false :: false :: skew123.drop 101 := by decide
    have hd1 : skew123.drop 100 = false :: skew123.drop 101 := by decide
    have hc : dotSpin skew123 (skew123.drop 100) = (3) := lag_cert skew123 (skew123.drop 100) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_100]
    decide
  have h_98 : labsEnergyFrom skew123 (skew123.drop 98) = 68 := by
    have hdk : skew123.drop 98 = true :: false :: skew123.drop 100 := by decide
    have hd1 : skew123.drop 99 = false :: skew123.drop 100 := by decide
    have hc : dotSpin skew123 (skew123.drop 99) = (0) := lag_cert skew123 (skew123.drop 99) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_99]
    decide
  have h_97 : labsEnergyFrom skew123 (skew123.drop 97) = 77 := by
    have hdk : skew123.drop 97 = false :: true :: skew123.drop 99 := by decide
    have hd1 : skew123.drop 98 = true :: skew123.drop 99 := by decide
    have hc : dotSpin skew123 (skew123.drop 98) = (3) := lag_cert skew123 (skew123.drop 98) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_98]
    decide
  have h_96 : labsEnergyFrom skew123 (skew123.drop 96) = 77 := by
    have hdk : skew123.drop 96 = true :: false :: skew123.drop 98 := by decide
    have hd1 : skew123.drop 97 = false :: skew123.drop 98 := by decide
    have hc : dotSpin skew123 (skew123.drop 97) = (0) := lag_cert skew123 (skew123.drop 97) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_97]
    decide
  have h_95 : labsEnergyFrom skew123 (skew123.drop 95) = 86 := by
    have hdk : skew123.drop 95 = false :: true :: skew123.drop 97 := by decide
    have hd1 : skew123.drop 96 = true :: skew123.drop 97 := by decide
    have hc : dotSpin skew123 (skew123.drop 96) = (3) := lag_cert skew123 (skew123.drop 96) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_96]
    decide
  have h_94 : labsEnergyFrom skew123 (skew123.drop 94) = 86 := by
    have hdk : skew123.drop 94 = false :: false :: skew123.drop 96 := by decide
    have hd1 : skew123.drop 95 = false :: skew123.drop 96 := by decide
    have hc : dotSpin skew123 (skew123.drop 95) = (0) := lag_cert skew123 (skew123.drop 95) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_95]
    decide
  have h_93 : labsEnergyFrom skew123 (skew123.drop 93) = 111 := by
    have hdk : skew123.drop 93 = true :: false :: skew123.drop 95 := by decide
    have hd1 : skew123.drop 94 = false :: skew123.drop 95 := by decide
    have hc : dotSpin skew123 (skew123.drop 94) = (-5) := lag_cert skew123 (skew123.drop 94) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_94]
    decide
  have h_92 : labsEnergyFrom skew123 (skew123.drop 92) = 111 := by
    have hdk : skew123.drop 92 = false :: true :: skew123.drop 94 := by decide
    have hd1 : skew123.drop 93 = true :: skew123.drop 94 := by decide
    have hc : dotSpin skew123 (skew123.drop 93) = (0) := lag_cert skew123 (skew123.drop 93) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_93]
    decide
  have h_91 : labsEnergyFrom skew123 (skew123.drop 91) = 112 := by
    have hdk : skew123.drop 91 = false :: false :: skew123.drop 93 := by decide
    have hd1 : skew123.drop 92 = false :: skew123.drop 93 := by decide
    have hc : dotSpin skew123 (skew123.drop 92) = (-1) := lag_cert skew123 (skew123.drop 92) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_92]
    decide
  have h_90 : labsEnergyFrom skew123 (skew123.drop 90) = 112 := by
    have hdk : skew123.drop 90 = true :: false :: skew123.drop 92 := by decide
    have hd1 : skew123.drop 91 = false :: skew123.drop 92 := by decide
    have hc : dotSpin skew123 (skew123.drop 91) = (0) := lag_cert skew123 (skew123.drop 91) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_91]
    decide
  have h_89 : labsEnergyFrom skew123 (skew123.drop 89) = 121 := by
    have hdk : skew123.drop 89 = false :: true :: skew123.drop 91 := by decide
    have hd1 : skew123.drop 90 = true :: skew123.drop 91 := by decide
    have hc : dotSpin skew123 (skew123.drop 90) = (3) := lag_cert skew123 (skew123.drop 90) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_90]
    decide
  have h_88 : labsEnergyFrom skew123 (skew123.drop 88) = 121 := by
    have hdk : skew123.drop 88 = false :: false :: skew123.drop 90 := by decide
    have hd1 : skew123.drop 89 = false :: skew123.drop 90 := by decide
    have hc : dotSpin skew123 (skew123.drop 89) = (0) := lag_cert skew123 (skew123.drop 89) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_89]
    decide
  have h_87 : labsEnergyFrom skew123 (skew123.drop 87) = 122 := by
    have hdk : skew123.drop 87 = false :: false :: skew123.drop 89 := by decide
    have hd1 : skew123.drop 88 = false :: skew123.drop 89 := by decide
    have hc : dotSpin skew123 (skew123.drop 88) = (-1) := lag_cert skew123 (skew123.drop 88) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_88]
    decide
  have h_86 : labsEnergyFrom skew123 (skew123.drop 86) = 122 := by
    have hdk : skew123.drop 86 = false :: false :: skew123.drop 88 := by decide
    have hd1 : skew123.drop 87 = false :: skew123.drop 88 := by decide
    have hc : dotSpin skew123 (skew123.drop 87) = (0) := lag_cert skew123 (skew123.drop 87) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_87]
    decide
  have h_85 : labsEnergyFrom skew123 (skew123.drop 85) = 291 := by
    have hdk : skew123.drop 85 = true :: false :: skew123.drop 87 := by decide
    have hd1 : skew123.drop 86 = false :: skew123.drop 87 := by decide
    have hc : dotSpin skew123 (skew123.drop 86) = (-13) := lag_cert skew123 (skew123.drop 86) (-13) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_86]
    decide
  have h_84 : labsEnergyFrom skew123 (skew123.drop 84) = 291 := by
    have hdk : skew123.drop 84 = true :: true :: skew123.drop 86 := by decide
    have hd1 : skew123.drop 85 = true :: skew123.drop 86 := by decide
    have hc : dotSpin skew123 (skew123.drop 85) = (0) := lag_cert skew123 (skew123.drop 85) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_85]
    decide
  have h_83 : labsEnergyFrom skew123 (skew123.drop 83) = 316 := by
    have hdk : skew123.drop 83 = false :: true :: skew123.drop 85 := by decide
    have hd1 : skew123.drop 84 = true :: skew123.drop 85 := by decide
    have hc : dotSpin skew123 (skew123.drop 84) = (-5) := lag_cert skew123 (skew123.drop 84) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_84]
    decide
  have h_82 : labsEnergyFrom skew123 (skew123.drop 82) = 316 := by
    have hdk : skew123.drop 82 = true :: false :: skew123.drop 84 := by decide
    have hd1 : skew123.drop 83 = false :: skew123.drop 84 := by decide
    have hc : dotSpin skew123 (skew123.drop 83) = (0) := lag_cert skew123 (skew123.drop 83) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_83]
    decide
  have h_81 : labsEnergyFrom skew123 (skew123.drop 81) = 317 := by
    have hdk : skew123.drop 81 = true :: true :: skew123.drop 83 := by decide
    have hd1 : skew123.drop 82 = true :: skew123.drop 83 := by decide
    have hc : dotSpin skew123 (skew123.drop 82) = (-1) := lag_cert skew123 (skew123.drop 82) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_82]
    decide
  have h_80 : labsEnergyFrom skew123 (skew123.drop 80) = 317 := by
    have hdk : skew123.drop 80 = true :: true :: skew123.drop 82 := by decide
    have hd1 : skew123.drop 81 = true :: skew123.drop 82 := by decide
    have hc : dotSpin skew123 (skew123.drop 81) = (0) := lag_cert skew123 (skew123.drop 81) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_81]
    decide
  have h_79 : labsEnergyFrom skew123 (skew123.drop 79) = 398 := by
    have hdk : skew123.drop 79 = false :: true :: skew123.drop 81 := by decide
    have hd1 : skew123.drop 80 = true :: skew123.drop 81 := by decide
    have hc : dotSpin skew123 (skew123.drop 80) = (-9) := lag_cert skew123 (skew123.drop 80) (-9) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_80]
    decide
  have h_78 : labsEnergyFrom skew123 (skew123.drop 78) = 398 := by
    have hdk : skew123.drop 78 = true :: false :: skew123.drop 80 := by decide
    have hd1 : skew123.drop 79 = false :: skew123.drop 80 := by decide
    have hc : dotSpin skew123 (skew123.drop 79) = (0) := lag_cert skew123 (skew123.drop 79) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_79]
    decide
  have h_77 : labsEnergyFrom skew123 (skew123.drop 77) = 399 := by
    have hdk : skew123.drop 77 = false :: true :: skew123.drop 79 := by decide
    have hd1 : skew123.drop 78 = true :: skew123.drop 79 := by decide
    have hc : dotSpin skew123 (skew123.drop 78) = (-1) := lag_cert skew123 (skew123.drop 78) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_78]
    decide
  have h_76 : labsEnergyFrom skew123 (skew123.drop 76) = 399 := by
    have hdk : skew123.drop 76 = true :: false :: skew123.drop 78 := by decide
    have hd1 : skew123.drop 77 = false :: skew123.drop 78 := by decide
    have hc : dotSpin skew123 (skew123.drop 77) = (0) := lag_cert skew123 (skew123.drop 77) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_77]
    decide
  have h_75 : labsEnergyFrom skew123 (skew123.drop 75) = 424 := by
    have hdk : skew123.drop 75 = false :: true :: skew123.drop 77 := by decide
    have hd1 : skew123.drop 76 = true :: skew123.drop 77 := by decide
    have hc : dotSpin skew123 (skew123.drop 76) = (-5) := lag_cert skew123 (skew123.drop 76) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_76]
    decide
  have h_74 : labsEnergyFrom skew123 (skew123.drop 74) = 424 := by
    have hdk : skew123.drop 74 = false :: false :: skew123.drop 76 := by decide
    have hd1 : skew123.drop 75 = false :: skew123.drop 76 := by decide
    have hc : dotSpin skew123 (skew123.drop 75) = (0) := lag_cert skew123 (skew123.drop 75) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_75]
    decide
  have h_73 : labsEnergyFrom skew123 (skew123.drop 73) = 425 := by
    have hdk : skew123.drop 73 = true :: false :: skew123.drop 75 := by decide
    have hd1 : skew123.drop 74 = false :: skew123.drop 75 := by decide
    have hc : dotSpin skew123 (skew123.drop 74) = (-1) := lag_cert skew123 (skew123.drop 74) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_74]
    decide
  have h_72 : labsEnergyFrom skew123 (skew123.drop 72) = 425 := by
    have hdk : skew123.drop 72 = true :: true :: skew123.drop 74 := by decide
    have hd1 : skew123.drop 73 = true :: skew123.drop 74 := by decide
    have hc : dotSpin skew123 (skew123.drop 73) = (0) := lag_cert skew123 (skew123.drop 73) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_73]
    decide
  have h_71 : labsEnergyFrom skew123 (skew123.drop 71) = 450 := by
    have hdk : skew123.drop 71 = true :: true :: skew123.drop 73 := by decide
    have hd1 : skew123.drop 72 = true :: skew123.drop 73 := by decide
    have hc : dotSpin skew123 (skew123.drop 72) = (-5) := lag_cert skew123 (skew123.drop 72) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_72]
    decide
  have h_70 : labsEnergyFrom skew123 (skew123.drop 70) = 450 := by
    have hdk : skew123.drop 70 = true :: true :: skew123.drop 72 := by decide
    have hd1 : skew123.drop 71 = true :: skew123.drop 72 := by decide
    have hc : dotSpin skew123 (skew123.drop 71) = (0) := lag_cert skew123 (skew123.drop 71) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_71]
    decide
  have h_69 : labsEnergyFrom skew123 (skew123.drop 69) = 451 := by
    have hdk : skew123.drop 69 = true :: true :: skew123.drop 71 := by decide
    have hd1 : skew123.drop 70 = true :: skew123.drop 71 := by decide
    have hc : dotSpin skew123 (skew123.drop 70) = (-1) := lag_cert skew123 (skew123.drop 70) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_70]
    decide
  have h_68 : labsEnergyFrom skew123 (skew123.drop 68) = 451 := by
    have hdk : skew123.drop 68 = true :: true :: skew123.drop 70 := by decide
    have hd1 : skew123.drop 69 = true :: skew123.drop 70 := by decide
    have hc : dotSpin skew123 (skew123.drop 69) = (0) := lag_cert skew123 (skew123.drop 69) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_69]
    decide
  have h_67 : labsEnergyFrom skew123 (skew123.drop 67) = 476 := by
    have hdk : skew123.drop 67 = true :: true :: skew123.drop 69 := by decide
    have hd1 : skew123.drop 68 = true :: skew123.drop 69 := by decide
    have hc : dotSpin skew123 (skew123.drop 68) = (-5) := lag_cert skew123 (skew123.drop 68) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_68]
    decide
  have h_66 : labsEnergyFrom skew123 (skew123.drop 66) = 476 := by
    have hdk : skew123.drop 66 = false :: true :: skew123.drop 68 := by decide
    have hd1 : skew123.drop 67 = true :: skew123.drop 68 := by decide
    have hc : dotSpin skew123 (skew123.drop 67) = (0) := lag_cert skew123 (skew123.drop 67) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_67]
    decide
  have h_65 : labsEnergyFrom skew123 (skew123.drop 65) = 477 := by
    have hdk : skew123.drop 65 = false :: false :: skew123.drop 67 := by decide
    have hd1 : skew123.drop 66 = false :: skew123.drop 67 := by decide
    have hc : dotSpin skew123 (skew123.drop 66) = (-1) := lag_cert skew123 (skew123.drop 66) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_66]
    decide
  have h_64 : labsEnergyFrom skew123 (skew123.drop 64) = 477 := by
    have hdk : skew123.drop 64 = false :: false :: skew123.drop 66 := by decide
    have hd1 : skew123.drop 65 = false :: skew123.drop 66 := by decide
    have hc : dotSpin skew123 (skew123.drop 65) = (0) := lag_cert skew123 (skew123.drop 65) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_65]
    decide
  have h_63 : labsEnergyFrom skew123 (skew123.drop 63) = 502 := by
    have hdk : skew123.drop 63 = false :: false :: skew123.drop 65 := by decide
    have hd1 : skew123.drop 64 = false :: skew123.drop 65 := by decide
    have hc : dotSpin skew123 (skew123.drop 64) = (-5) := lag_cert skew123 (skew123.drop 64) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_64]
    decide
  have h_62 : labsEnergyFrom skew123 (skew123.drop 62) = 502 := by
    have hdk : skew123.drop 62 = false :: false :: skew123.drop 64 := by decide
    have hd1 : skew123.drop 63 = false :: skew123.drop 64 := by decide
    have hc : dotSpin skew123 (skew123.drop 63) = (0) := lag_cert skew123 (skew123.drop 63) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_63]
    decide
  have h_61 : labsEnergyFrom skew123 (skew123.drop 61) = 503 := by
    have hdk : skew123.drop 61 = false :: false :: skew123.drop 63 := by decide
    have hd1 : skew123.drop 62 = false :: skew123.drop 63 := by decide
    have hc : dotSpin skew123 (skew123.drop 62) = (-1) := lag_cert skew123 (skew123.drop 62) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_62]
    decide
  have h_60 : labsEnergyFrom skew123 (skew123.drop 60) = 503 := by
    have hdk : skew123.drop 60 = true :: false :: skew123.drop 62 := by decide
    have hd1 : skew123.drop 61 = false :: skew123.drop 62 := by decide
    have hc : dotSpin skew123 (skew123.drop 61) = (0) := lag_cert skew123 (skew123.drop 61) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_61]
    decide
  have h_59 : labsEnergyFrom skew123 (skew123.drop 59) = 528 := by
    have hdk : skew123.drop 59 = false :: true :: skew123.drop 61 := by decide
    have hd1 : skew123.drop 60 = true :: skew123.drop 61 := by decide
    have hc : dotSpin skew123 (skew123.drop 60) = (-5) := lag_cert skew123 (skew123.drop 60) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_60]
    decide
  have h_58 : labsEnergyFrom skew123 (skew123.drop 58) = 528 := by
    have hdk : skew123.drop 58 = true :: false :: skew123.drop 60 := by decide
    have hd1 : skew123.drop 59 = false :: skew123.drop 60 := by decide
    have hc : dotSpin skew123 (skew123.drop 59) = (0) := lag_cert skew123 (skew123.drop 59) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_59]
    decide
  have h_57 : labsEnergyFrom skew123 (skew123.drop 57) = 553 := by
    have hdk : skew123.drop 57 = false :: true :: skew123.drop 59 := by decide
    have hd1 : skew123.drop 58 = true :: skew123.drop 59 := by decide
    have hc : dotSpin skew123 (skew123.drop 58) = (-5) := lag_cert skew123 (skew123.drop 58) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_58]
    decide
  have h_56 : labsEnergyFrom skew123 (skew123.drop 56) = 553 := by
    have hdk : skew123.drop 56 = true :: false :: skew123.drop 58 := by decide
    have hd1 : skew123.drop 57 = false :: skew123.drop 58 := by decide
    have hc : dotSpin skew123 (skew123.drop 57) = (0) := lag_cert skew123 (skew123.drop 57) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_57]
    decide
  have h_55 : labsEnergyFrom skew123 (skew123.drop 55) = 562 := by
    have hdk : skew123.drop 55 = true :: true :: skew123.drop 57 := by decide
    have hd1 : skew123.drop 56 = true :: skew123.drop 57 := by decide
    have hc : dotSpin skew123 (skew123.drop 56) = (3) := lag_cert skew123 (skew123.drop 56) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_56]
    decide
  have h_54 : labsEnergyFrom skew123 (skew123.drop 54) = 562 := by
    have hdk : skew123.drop 54 = false :: true :: skew123.drop 56 := by decide
    have hd1 : skew123.drop 55 = true :: skew123.drop 56 := by decide
    have hc : dotSpin skew123 (skew123.drop 55) = (0) := lag_cert skew123 (skew123.drop 55) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_55]
    decide
  have h_53 : labsEnergyFrom skew123 (skew123.drop 53) = 563 := by
    have hdk : skew123.drop 53 = true :: false :: skew123.drop 55 := by decide
    have hd1 : skew123.drop 54 = false :: skew123.drop 55 := by decide
    have hc : dotSpin skew123 (skew123.drop 54) = (-1) := lag_cert skew123 (skew123.drop 54) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_54]
    decide
  have h_52 : labsEnergyFrom skew123 (skew123.drop 52) = 563 := by
    have hdk : skew123.drop 52 = false :: true :: skew123.drop 54 := by decide
    have hd1 : skew123.drop 53 = true :: skew123.drop 54 := by decide
    have hc : dotSpin skew123 (skew123.drop 53) = (0) := lag_cert skew123 (skew123.drop 53) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_53]
    decide
  have h_51 : labsEnergyFrom skew123 (skew123.drop 51) = 588 := by
    have hdk : skew123.drop 51 = true :: false :: skew123.drop 53 := by decide
    have hd1 : skew123.drop 52 = false :: skew123.drop 53 := by decide
    have hc : dotSpin skew123 (skew123.drop 52) = (-5) := lag_cert skew123 (skew123.drop 52) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_52]
    decide
  have h_50 : labsEnergyFrom skew123 (skew123.drop 50) = 588 := by
    have hdk : skew123.drop 50 = false :: true :: skew123.drop 52 := by decide
    have hd1 : skew123.drop 51 = true :: skew123.drop 52 := by decide
    have hc : dotSpin skew123 (skew123.drop 51) = (0) := lag_cert skew123 (skew123.drop 51) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_51]
    decide
  have h_49 : labsEnergyFrom skew123 (skew123.drop 49) = 589 := by
    have hdk : skew123.drop 49 = true :: false :: skew123.drop 51 := by decide
    have hd1 : skew123.drop 50 = false :: skew123.drop 51 := by decide
    have hc : dotSpin skew123 (skew123.drop 50) = (-1) := lag_cert skew123 (skew123.drop 50) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_50]
    decide
  have h_48 : labsEnergyFrom skew123 (skew123.drop 48) = 589 := by
    have hdk : skew123.drop 48 = true :: true :: skew123.drop 50 := by decide
    have hd1 : skew123.drop 49 = true :: skew123.drop 50 := by decide
    have hc : dotSpin skew123 (skew123.drop 49) = (0) := lag_cert skew123 (skew123.drop 49) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_49]
    decide
  have h_47 : labsEnergyFrom skew123 (skew123.drop 47) = 598 := by
    have hdk : skew123.drop 47 = false :: true :: skew123.drop 49 := by decide
    have hd1 : skew123.drop 48 = true :: skew123.drop 49 := by decide
    have hc : dotSpin skew123 (skew123.drop 48) = (3) := lag_cert skew123 (skew123.drop 48) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_48]
    decide
  have h_46 : labsEnergyFrom skew123 (skew123.drop 46) = 598 := by
    have hdk : skew123.drop 46 = false :: false :: skew123.drop 48 := by decide
    have hd1 : skew123.drop 47 = false :: skew123.drop 48 := by decide
    have hc : dotSpin skew123 (skew123.drop 47) = (0) := lag_cert skew123 (skew123.drop 47) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_47]
    decide
  have h_45 : labsEnergyFrom skew123 (skew123.drop 45) = 607 := by
    have hdk : skew123.drop 45 = false :: false :: skew123.drop 47 := by decide
    have hd1 : skew123.drop 46 = false :: skew123.drop 47 := by decide
    have hc : dotSpin skew123 (skew123.drop 46) = (3) := lag_cert skew123 (skew123.drop 46) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_46]
    decide
  have h_44 : labsEnergyFrom skew123 (skew123.drop 44) = 607 := by
    have hdk : skew123.drop 44 = false :: false :: skew123.drop 46 := by decide
    have hd1 : skew123.drop 45 = false :: skew123.drop 46 := by decide
    have hc : dotSpin skew123 (skew123.drop 45) = (0) := lag_cert skew123 (skew123.drop 45) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_45]
    decide
  have h_43 : labsEnergyFrom skew123 (skew123.drop 43) = 608 := by
    have hdk : skew123.drop 43 = false :: false :: skew123.drop 45 := by decide
    have hd1 : skew123.drop 44 = false :: skew123.drop 45 := by decide
    have hc : dotSpin skew123 (skew123.drop 44) = (-1) := lag_cert skew123 (skew123.drop 44) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_44]
    decide
  have h_42 : labsEnergyFrom skew123 (skew123.drop 42) = 608 := by
    have hdk : skew123.drop 42 = false :: false :: skew123.drop 44 := by decide
    have hd1 : skew123.drop 43 = false :: skew123.drop 44 := by decide
    have hc : dotSpin skew123 (skew123.drop 43) = (0) := lag_cert skew123 (skew123.drop 43) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_43]
    decide
  have h_41 : labsEnergyFrom skew123 (skew123.drop 41) = 617 := by
    have hdk : skew123.drop 41 = true :: false :: skew123.drop 43 := by decide
    have hd1 : skew123.drop 42 = false :: skew123.drop 43 := by decide
    have hc : dotSpin skew123 (skew123.drop 42) = (3) := lag_cert skew123 (skew123.drop 42) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_42]
    decide
  have h_40 : labsEnergyFrom skew123 (skew123.drop 40) = 617 := by
    have hdk : skew123.drop 40 = false :: true :: skew123.drop 42 := by decide
    have hd1 : skew123.drop 41 = true :: skew123.drop 42 := by decide
    have hc : dotSpin skew123 (skew123.drop 41) = (0) := lag_cert skew123 (skew123.drop 41) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_41]
    decide
  have h_39 : labsEnergyFrom skew123 (skew123.drop 39) = 618 := by
    have hdk : skew123.drop 39 = false :: false :: skew123.drop 41 := by decide
    have hd1 : skew123.drop 40 = false :: skew123.drop 41 := by decide
    have hc : dotSpin skew123 (skew123.drop 40) = (-1) := lag_cert skew123 (skew123.drop 40) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_40]
    decide
  have h_38 : labsEnergyFrom skew123 (skew123.drop 38) = 618 := by
    have hdk : skew123.drop 38 = false :: false :: skew123.drop 40 := by decide
    have hd1 : skew123.drop 39 = false :: skew123.drop 40 := by decide
    have hc : dotSpin skew123 (skew123.drop 39) = (0) := lag_cert skew123 (skew123.drop 39) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_39]
    decide
  have h_37 : labsEnergyFrom skew123 (skew123.drop 37) = 619 := by
    have hdk : skew123.drop 37 = true :: false :: skew123.drop 39 := by decide
    have hd1 : skew123.drop 38 = false :: skew123.drop 39 := by decide
    have hc : dotSpin skew123 (skew123.drop 38) = (-1) := lag_cert skew123 (skew123.drop 38) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_38]
    decide
  have h_36 : labsEnergyFrom skew123 (skew123.drop 36) = 619 := by
    have hdk : skew123.drop 36 = true :: true :: skew123.drop 38 := by decide
    have hd1 : skew123.drop 37 = true :: skew123.drop 38 := by decide
    have hc : dotSpin skew123 (skew123.drop 37) = (0) := lag_cert skew123 (skew123.drop 37) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_37]
    decide
  have h_35 : labsEnergyFrom skew123 (skew123.drop 35) = 628 := by
    have hdk : skew123.drop 35 = false :: true :: skew123.drop 37 := by decide
    have hd1 : skew123.drop 36 = true :: skew123.drop 37 := by decide
    have hc : dotSpin skew123 (skew123.drop 36) = (3) := lag_cert skew123 (skew123.drop 36) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_36]
    decide
  have h_34 : labsEnergyFrom skew123 (skew123.drop 34) = 628 := by
    have hdk : skew123.drop 34 = true :: false :: skew123.drop 36 := by decide
    have hd1 : skew123.drop 35 = false :: skew123.drop 36 := by decide
    have hc : dotSpin skew123 (skew123.drop 35) = (0) := lag_cert skew123 (skew123.drop 35) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_35]
    decide
  have h_33 : labsEnergyFrom skew123 (skew123.drop 33) = 637 := by
    have hdk : skew123.drop 33 = false :: true :: skew123.drop 35 := by decide
    have hd1 : skew123.drop 34 = true :: skew123.drop 35 := by decide
    have hc : dotSpin skew123 (skew123.drop 34) = (3) := lag_cert skew123 (skew123.drop 34) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_34]
    decide
  have h_32 : labsEnergyFrom skew123 (skew123.drop 32) = 637 := by
    have hdk : skew123.drop 32 = false :: false :: skew123.drop 34 := by decide
    have hd1 : skew123.drop 33 = false :: skew123.drop 34 := by decide
    have hc : dotSpin skew123 (skew123.drop 33) = (0) := lag_cert skew123 (skew123.drop 33) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_33]
    decide
  have h_31 : labsEnergyFrom skew123 (skew123.drop 31) = 686 := by
    have hdk : skew123.drop 31 = false :: false :: skew123.drop 33 := by decide
    have hd1 : skew123.drop 32 = false :: skew123.drop 33 := by decide
    have hc : dotSpin skew123 (skew123.drop 32) = (7) := lag_cert skew123 (skew123.drop 32) (7) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_32]
    decide
  have h_30 : labsEnergyFrom skew123 (skew123.drop 30) = 686 := by
    have hdk : skew123.drop 30 = true :: false :: skew123.drop 32 := by decide
    have hd1 : skew123.drop 31 = false :: skew123.drop 32 := by decide
    have hc : dotSpin skew123 (skew123.drop 31) = (0) := lag_cert skew123 (skew123.drop 31) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_31]
    decide
  have h_29 : labsEnergyFrom skew123 (skew123.drop 29) = 687 := by
    have hdk : skew123.drop 29 = true :: true :: skew123.drop 31 := by decide
    have hd1 : skew123.drop 30 = true :: skew123.drop 31 := by decide
    have hc : dotSpin skew123 (skew123.drop 30) = (-1) := lag_cert skew123 (skew123.drop 30) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_30]
    decide
  have h_28 : labsEnergyFrom skew123 (skew123.drop 28) = 687 := by
    have hdk : skew123.drop 28 = true :: true :: skew123.drop 30 := by decide
    have hd1 : skew123.drop 29 = true :: skew123.drop 30 := by decide
    have hc : dotSpin skew123 (skew123.drop 29) = (0) := lag_cert skew123 (skew123.drop 29) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_29]
    decide
  have h_27 : labsEnergyFrom skew123 (skew123.drop 27) = 712 := by
    have hdk : skew123.drop 27 = false :: true :: skew123.drop 29 := by decide
    have hd1 : skew123.drop 28 = true :: skew123.drop 29 := by decide
    have hc : dotSpin skew123 (skew123.drop 28) = (-5) := lag_cert skew123 (skew123.drop 28) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_28]
    decide
  have h_26 : labsEnergyFrom skew123 (skew123.drop 26) = 712 := by
    have hdk : skew123.drop 26 = false :: false :: skew123.drop 28 := by decide
    have hd1 : skew123.drop 27 = false :: skew123.drop 28 := by decide
    have hc : dotSpin skew123 (skew123.drop 27) = (0) := lag_cert skew123 (skew123.drop 27) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_27]
    decide
  have h_25 : labsEnergyFrom skew123 (skew123.drop 25) = 721 := by
    have hdk : skew123.drop 25 = false :: false :: skew123.drop 27 := by decide
    have hd1 : skew123.drop 26 = false :: skew123.drop 27 := by decide
    have hc : dotSpin skew123 (skew123.drop 26) = (3) := lag_cert skew123 (skew123.drop 26) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_26]
    decide
  have h_24 : labsEnergyFrom skew123 (skew123.drop 24) = 721 := by
    have hdk : skew123.drop 24 = false :: false :: skew123.drop 26 := by decide
    have hd1 : skew123.drop 25 = false :: skew123.drop 26 := by decide
    have hc : dotSpin skew123 (skew123.drop 25) = (0) := lag_cert skew123 (skew123.drop 25) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_25]
    decide
  have h_23 : labsEnergyFrom skew123 (skew123.drop 23) = 722 := by
    have hdk : skew123.drop 23 = false :: false :: skew123.drop 25 := by decide
    have hd1 : skew123.drop 24 = false :: skew123.drop 25 := by decide
    have hc : dotSpin skew123 (skew123.drop 24) = (-1) := lag_cert skew123 (skew123.drop 24) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_24]
    decide
  have h_22 : labsEnergyFrom skew123 (skew123.drop 22) = 722 := by
    have hdk : skew123.drop 22 = true :: false :: skew123.drop 24 := by decide
    have hd1 : skew123.drop 23 = false :: skew123.drop 24 := by decide
    have hc : dotSpin skew123 (skew123.drop 23) = (0) := lag_cert skew123 (skew123.drop 23) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_23]
    decide
  have h_21 : labsEnergyFrom skew123 (skew123.drop 21) = 731 := by
    have hdk : skew123.drop 21 = true :: true :: skew123.drop 23 := by decide
    have hd1 : skew123.drop 22 = true :: skew123.drop 23 := by decide
    have hc : dotSpin skew123 (skew123.drop 22) = (3) := lag_cert skew123 (skew123.drop 22) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_22]
    decide
  have h_20 : labsEnergyFrom skew123 (skew123.drop 20) = 731 := by
    have hdk : skew123.drop 20 = false :: true :: skew123.drop 22 := by decide
    have hd1 : skew123.drop 21 = true :: skew123.drop 22 := by decide
    have hc : dotSpin skew123 (skew123.drop 21) = (0) := lag_cert skew123 (skew123.drop 21) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_21]
    decide
  have h_19 : labsEnergyFrom skew123 (skew123.drop 19) = 732 := by
    have hdk : skew123.drop 19 = true :: false :: skew123.drop 21 := by decide
    have hd1 : skew123.drop 20 = false :: skew123.drop 21 := by decide
    have hc : dotSpin skew123 (skew123.drop 20) = (-1) := lag_cert skew123 (skew123.drop 20) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_20]
    decide
  have h_18 : labsEnergyFrom skew123 (skew123.drop 18) = 732 := by
    have hdk : skew123.drop 18 = false :: true :: skew123.drop 20 := by decide
    have hd1 : skew123.drop 19 = true :: skew123.drop 20 := by decide
    have hc : dotSpin skew123 (skew123.drop 19) = (0) := lag_cert skew123 (skew123.drop 19) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_19]
    decide
  have h_17 : labsEnergyFrom skew123 (skew123.drop 17) = 757 := by
    have hdk : skew123.drop 17 = false :: false :: skew123.drop 19 := by decide
    have hd1 : skew123.drop 18 = false :: skew123.drop 19 := by decide
    have hc : dotSpin skew123 (skew123.drop 18) = (-5) := lag_cert skew123 (skew123.drop 18) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_18]
    decide
  have h_16 : labsEnergyFrom skew123 (skew123.drop 16) = 757 := by
    have hdk : skew123.drop 16 = false :: false :: skew123.drop 18 := by decide
    have hd1 : skew123.drop 17 = false :: skew123.drop 18 := by decide
    have hc : dotSpin skew123 (skew123.drop 17) = (0) := lag_cert skew123 (skew123.drop 17) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_17]
    decide
  have h_15 : labsEnergyFrom skew123 (skew123.drop 15) = 766 := by
    have hdk : skew123.drop 15 = true :: false :: skew123.drop 17 := by decide
    have hd1 : skew123.drop 16 = false :: skew123.drop 17 := by decide
    have hc : dotSpin skew123 (skew123.drop 16) = (3) := lag_cert skew123 (skew123.drop 16) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_16]
    decide
  have h_14 : labsEnergyFrom skew123 (skew123.drop 14) = 766 := by
    have hdk : skew123.drop 14 = false :: true :: skew123.drop 16 := by decide
    have hd1 : skew123.drop 15 = true :: skew123.drop 16 := by decide
    have hc : dotSpin skew123 (skew123.drop 15) = (0) := lag_cert skew123 (skew123.drop 15) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_15]
    decide
  have h_13 : labsEnergyFrom skew123 (skew123.drop 13) = 847 := by
    have hdk : skew123.drop 13 = true :: false :: skew123.drop 15 := by decide
    have hd1 : skew123.drop 14 = false :: skew123.drop 15 := by decide
    have hc : dotSpin skew123 (skew123.drop 14) = (-9) := lag_cert skew123 (skew123.drop 14) (-9) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_14]
    decide
  have h_12 : labsEnergyFrom skew123 (skew123.drop 12) = 847 := by
    have hdk : skew123.drop 12 = true :: true :: skew123.drop 14 := by decide
    have hd1 : skew123.drop 13 = true :: skew123.drop 14 := by decide
    have hc : dotSpin skew123 (skew123.drop 13) = (0) := lag_cert skew123 (skew123.drop 13) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_13]
    decide
  have h_11 : labsEnergyFrom skew123 (skew123.drop 11) = 848 := by
    have hdk : skew123.drop 11 = true :: true :: skew123.drop 13 := by decide
    have hd1 : skew123.drop 12 = true :: skew123.drop 13 := by decide
    have hc : dotSpin skew123 (skew123.drop 12) = (-1) := lag_cert skew123 (skew123.drop 12) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_12]
    decide
  have h_10 : labsEnergyFrom skew123 (skew123.drop 10) = 848 := by
    have hdk : skew123.drop 10 = false :: true :: skew123.drop 12 := by decide
    have hd1 : skew123.drop 11 = true :: skew123.drop 12 := by decide
    have hc : dotSpin skew123 (skew123.drop 11) = (0) := lag_cert skew123 (skew123.drop 11) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_11]
    decide
  have h_9 : labsEnergyFrom skew123 (skew123.drop 9) = 849 := by
    have hdk : skew123.drop 9 = true :: false :: skew123.drop 11 := by decide
    have hd1 : skew123.drop 10 = false :: skew123.drop 11 := by decide
    have hc : dotSpin skew123 (skew123.drop 10) = (-1) := lag_cert skew123 (skew123.drop 10) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_10]
    decide
  have h_8 : labsEnergyFrom skew123 (skew123.drop 8) = 849 := by
    have hdk : skew123.drop 8 = false :: true :: skew123.drop 10 := by decide
    have hd1 : skew123.drop 9 = true :: skew123.drop 10 := by decide
    have hc : dotSpin skew123 (skew123.drop 9) = (0) := lag_cert skew123 (skew123.drop 9) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_9]
    decide
  have h_7 : labsEnergyFrom skew123 (skew123.drop 7) = 858 := by
    have hdk : skew123.drop 7 = false :: false :: skew123.drop 9 := by decide
    have hd1 : skew123.drop 8 = false :: skew123.drop 9 := by decide
    have hc : dotSpin skew123 (skew123.drop 8) = (3) := lag_cert skew123 (skew123.drop 8) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_8]
    decide
  have h_6 : labsEnergyFrom skew123 (skew123.drop 6) = 858 := by
    have hdk : skew123.drop 6 = true :: false :: skew123.drop 8 := by decide
    have hd1 : skew123.drop 7 = false :: skew123.drop 8 := by decide
    have hc : dotSpin skew123 (skew123.drop 7) = (0) := lag_cert skew123 (skew123.drop 7) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_7]
    decide
  have h_5 : labsEnergyFrom skew123 (skew123.drop 5) = 859 := by
    have hdk : skew123.drop 5 = true :: true :: skew123.drop 7 := by decide
    have hd1 : skew123.drop 6 = true :: skew123.drop 7 := by decide
    have hc : dotSpin skew123 (skew123.drop 6) = (-1) := lag_cert skew123 (skew123.drop 6) (-1) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_6]
    decide
  have h_4 : labsEnergyFrom skew123 (skew123.drop 4) = 859 := by
    have hdk : skew123.drop 4 = false :: true :: skew123.drop 6 := by decide
    have hd1 : skew123.drop 5 = true :: skew123.drop 6 := by decide
    have hc : dotSpin skew123 (skew123.drop 5) = (0) := lag_cert skew123 (skew123.drop 5) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_5]
    decide
  have h_3 : labsEnergyFrom skew123 (skew123.drop 3) = 884 := by
    have hdk : skew123.drop 3 = true :: false :: skew123.drop 5 := by decide
    have hd1 : skew123.drop 4 = false :: skew123.drop 5 := by decide
    have hc : dotSpin skew123 (skew123.drop 4) = (-5) := lag_cert skew123 (skew123.drop 4) (-5) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_4]
    decide
  have h_2 : labsEnergyFrom skew123 (skew123.drop 2) = 884 := by
    have hdk : skew123.drop 2 = true :: true :: skew123.drop 4 := by decide
    have hd1 : skew123.drop 3 = true :: skew123.drop 4 := by decide
    have hc : dotSpin skew123 (skew123.drop 3) = (0) := lag_cert skew123 (skew123.drop 3) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_3]
    decide
  have h_1 : labsEnergyFrom skew123 (skew123.drop 1) = 893 := by
    have hdk : skew123.drop 1 = false :: true :: skew123.drop 3 := by decide
    have hd1 : skew123.drop 2 = true :: skew123.drop 3 := by decide
    have hc : dotSpin skew123 (skew123.drop 2) = (3) := lag_cert skew123 (skew123.drop 2) (3) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_2]
    decide
  have h_0 : labsEnergyFrom skew123 (skew123.drop 0) = 893 := by
    have hdk : skew123.drop 0 = false :: false :: skew123.drop 2 := by decide
    have hd1 : skew123.drop 1 = false :: skew123.drop 2 := by decide
    have hc : dotSpin skew123 (skew123.drop 1) = (0) := lag_cert skew123 (skew123.drop 1) (0) (by decide)
    rw [hdk, labsEnergyFrom, ← hd1, hc, h_1]
    decide
  exact h_0

theorem skew123_verified :
    skew123.length = 123 ∧
    labsEnergy skew123 = 893 ∧
    isSkewSymmetric skew123 = true := by
  have hlen : skew123.length = 123 := by simp [skew123]
  have he : labsEnergy skew123 = 893 := skew123_energy_eq
  have hskew : isSkewSymmetric skew123 = true := by simp [isSkewSymmetric, skew123, checkSkewPairs]
  exact ⟨hlen, he, hskew⟩

end BernasconiRecords
