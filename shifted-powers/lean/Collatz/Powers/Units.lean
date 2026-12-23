module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Precision after taking a shifted power of an odd number

Keep one class modulo two for odd exponents and one class modulo four
for even exponents. The exact loss of precision on such a class is the
multiplicity of two in the exponent.
-/

@[expose] public section

namespace Collatz.Powers

variable {d u v : ℕ}

/-- Number of low bits needed to fix the branch of the power map. -/
def branch (d : ℕ) : ℕ := if d%2 = 1 then 1 else 2

/-- Number of forced even inputs after the initial odd run. -/
noncomputable def zeros (d : ℕ) : ℕ := branch d + multiplicity 2 d

lemma branch_cases (d : ℕ) : branch d = 1 ∨ branch d = 2 := by
  unfold branch
  split <;> simp

lemma zeros_odd (ho : d%2 = 1) : zeros d = 1 := by
  have hd : FiniteMultiplicity 2 d := Nat.finiteMultiplicity_iff.mpr ⟨by decide,by omega⟩
  rw [zeros,(multiplicity_eq_zero hd).mpr (by omega : ¬2 ∣ d)]
  simp [branch,ho]

lemma zeros_even (he : d%2 = 0) : zeros d = 2 + multiplicity 2 d := by
  simp [zeros,branch,he]

lemma zeros_le (d : ℕ) : branch d ≤ zeros d := Nat.le_add_right _ _

lemma zeros_pos (d : ℕ) : 0 < zeros d := by
  have := branch_cases d
  have := zeros_le d
  omega

theorem forced_divisibility (hd : 0 < d) (hu : u%2 = 1) :
    2^(zeros d) ∣ u^d - 1 := by
  by_cases h : d%2 = 1
  · rw [zeros_odd h]
    have : u^d%2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hu).pow)
    omega
  rw [zeros_even (by omega : d%2 = 0)]
  by_cases hu1 : u = 1
  · simp [hu1]
  have hp : 1 < u^d := Nat.one_lt_pow hd.ne' (by omega)
  apply (multiplicity_dvd_iff_le (Nat.sub_ne_zero_of_lt hp)).mpr
  rw [Nat.add_comm]
  exact Nat.multiplicity_pow_two_sub_one_ge (by omega) (by omega) hd.ne'
    (Nat.even_iff.mpr (by omega))

/-- Mathlib's two forms of lifting the exponent, combined on the selected branch. -/
lemma precision_order (hd : 0 < d) (hv : v%2 = 1)
    (h : u ≡ v [MOD 2^(branch d)]) :
    emultiplicity 2 ((v:ℤ)^d-(u:ℤ)^d) =
      emultiplicity 2 ((v:ℤ)-(u:ℤ)) + ↑(multiplicity 2 d) := by
  rw [Nat.modEq_iff_dvd] at h
  have hv' : ¬(2:ℤ) ∣ (v:ℤ) := by omega
  by_cases ho : d%2 = 1
  · have h2 : (2:ℤ) ∣ (v:ℤ)-(u:ℤ) := by simpa [branch,ho] using h
    have h0 : multiplicity 2 d = 0 := (multiplicity_eq_zero
      (Nat.finiteMultiplicity_iff.mpr ⟨by decide,hd⟩)).mpr (by omega)
    rw [h0,Nat.cast_zero,add_zero]
    exact emultiplicity_pow_sub_pow_of_prime Int.prime_two h2 hv' (by omega)
  have h4 : (4:ℤ) ∣ (v:ℤ)-(u:ℤ) := by norm_num [branch,ho] at h; exact h
  rw [Int.two_pow_sub_pow' d h4 hv', multiplicity_eq_emultiplicity hd.ne']
  norm_cast

theorem power_precision (hd : 0 < d) (hv : v%2 = 1)
    (h : u ≡ v [MOD 2^(branch d)]) (n : ℕ) :
    u^d ≡ v^d [MOD 2^(n + multiplicity 2 d)] ↔ u ≡ v [MOD 2^n] := by
  rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd]
  simp only [Nat.cast_pow,Nat.cast_ofNat,pow_dvd_iff_le_emultiplicity,
    precision_order hd hv h,Nat.cast_add,ENat.add_le_add_iff_right (ENat.natCast_ne_top _)]

noncomputable def afterZeros (d u : ℕ) := (u^d-1)/2^(zeros d)

lemma afterZeros_exact (hd : 0 < d) (hu : u%2 = 1) :
    2^(zeros d)*afterZeros d u + 1 = u^d := by
  unfold afterZeros
  rw [Nat.mul_div_cancel' (forced_divisibility hd hu)]
  exact Nat.sub_add_cancel (Nat.pow_pos (by omega))

theorem afterZeros_iff (hd : 0 < d) (hu : u%2 = 1) (hv : v%2 = 1)
    (h : u ≡ v [MOD 2^(branch d)]) (n : ℕ) :
    afterZeros d u ≡ afterZeros d v [MOD 2^n] ↔
      u ≡ v [MOD 2^(branch d+n)] := by
  rw [← power_precision hd hv h]
  rw [← afterZeros_exact hd hu,← afterZeros_exact hd hv]
  rw [show branch d+n+multiplicity 2 d = zeros d+n by unfold zeros;omega, Nat.pow_add]
  exact ⟨fun hh => (hh.mul_left' _).add_right 1, fun hh =>
    Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt (Nat.pow_pos (by decide))) (hh.add_right_cancel' 1)⟩

lemma progression_odd {a b : ℕ} (ha : a%2 = 1) (hb : b%2 = 1) (d i : ℕ) :
    (a * (b + 2^(branch d)*i))%2 = 1 := by
  have hd : 2 ∣ 2^(branch d)*i :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (by have := branch_cases d; omega)) _
  have h : (b+2^(branch d)*i)%2 = 1 := by omega
  rw [Nat.mul_mod,ha,h]

/-- The states after the forced even steps run through a complete residue
system at every precision as the index runs through one. -/
theorem progression_precision {a b : ℕ} (hd : 0 < d) (ha : a%2 = 1) (hb : b%2 = 1)
    (n i j : ℕ) :
    afterZeros d (a*(b+2^(branch d)*i)) ≡ afterZeros d (a*(b+2^(branch d)*j)) [MOD 2^n] ↔
      i ≡ j [MOD 2^n] := by
  have hc : a*(b+2^(branch d)*i) ≡ a*(b+2^(branch d)*j) [MOD 2^(branch d)] := by
    apply Nat.ModEq.mul_left
    have hi : b+2^(branch d)*i ≡ b [MOD 2^(branch d)] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    have hj : b+2^(branch d)*j ≡ b [MOD 2^(branch d)] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    exact hi.trans hj.symm
  rw [afterZeros_iff hd (progression_odd ha hb d i) (progression_odd ha hb d j) hc]
  have hp : Nat.Coprime (2^(branch d+n)) a :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha)).pow_left _
  constructor
  · intro h
    have hh := (Nat.ModEq.cancel_left_of_coprime hp h).add_left_cancel' b
    rw [Nat.pow_add] at hh
    exact Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt (Nat.pow_pos (by decide))) hh
  intro h
  rw [Nat.pow_add]
  exact ((h.mul_left' _).add_left b).mul_left a

end Collatz.Powers
