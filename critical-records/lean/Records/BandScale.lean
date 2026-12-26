module

public import Records.BandLower
public import Records.CountV

/-! Finite duration bands, entropy normalization and the density of a prescribed terminal parity. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {n S t : ℕ} {D D' u c : ℝ}

def slots (D : ℝ) (n : ℕ) :=
  (range (⌊log 3/log 2*n + D⌋₊+1)).filter fun S : ℕ => |(S:ℝ)-log 3/log 2*n| ≤ D

lemma in_slots : S ∈ slots D n ↔ |(S:ℝ)-log 3/log 2*n| ≤ D := by
  rw [slots,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
    (by linarith [(abs_le.mp h).2]))),h⟩⟩

lemma slots_mono (h : D ≤ D') (n : ℕ) : slots D n ⊆ slots D' n :=
  fun _ hu => in_slots.mpr ((in_slots.mp hu).trans h)

lemma slots_card (hD : 0 ≤ D) (n : ℕ) : ((slots D n).card:ℝ) ≤ 2*D+1 := by
  rcases (slots D n).eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]; positivity
  let s := (slots D n).min' h
  have hs := (abs_le.mp (in_slots.mp (min'_mem _ h))).1
  have hu : slots D n ⊆ Icc s (s+⌊2*D⌋₊) := by
    intro t ht
    have hl : s ≤ t := min'_le _ _ ht
    have he : t-s ≤ ⌊2*D⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub hl]
      unfold s
      linarith [(abs_le.mp (in_slots.mp ht)).2]
    exact mem_Icc.mpr ⟨hl,by omega⟩
  have hc := card_le_card hu
  rw [Nat.card_Icc,show s+⌊2*D⌋₊+1-s=⌊2*D⌋₊+1 by omega] at hc
  exact (show ((slots D n).card:ℝ) ≤ (⌊2*D⌋₊:ℝ)+1 by exact_mod_cast hc).trans
    (add_le_add_left (Nat.floor_le (by positivity)) _)

def entropyScale (n : ℕ) := (3:ℝ)^(theta*n)
def size (n : ℕ) := entropyScale n * db n
def densityScale (n : ℕ) := size n / 3^n
def number (n S : ℕ) (u : ℝ) : ℝ := multiplicity (actual n u (S := S))
def mass (D : ℝ) (n : ℕ) (u : ℝ) := ∑ S ∈ slots D n, number n S u
def density (D : ℝ) (n : ℕ) (u : ℝ) :=
  ∑ S ∈ slots D n, number n S u / 2^(S+1)

lemma entropy_pos (n : ℕ) : 0 < entropyScale n := by unfold entropyScale; positivity
lemma size_pos (n : ℕ) : 0 < size n := mul_pos (entropy_pos n) (decay_pos n)
lemma densityScale_pos (n : ℕ) : 0 < densityScale n := div_pos (size_pos n) (by positivity)
lemma number_nn (n S : ℕ) (u : ℝ) : 0 ≤ number n S u := Nat.cast_nonneg _
lemma mass_nn (D : ℝ) (n : ℕ) (u : ℝ) : 0 ≤ mass D n u := sum_nonneg fun _ _ => number_nn _ _ _
lemma density_nn (D : ℝ) (n : ℕ) (u : ℝ) : 0 ≤ density D n u :=
  sum_nonneg fun _ _ => div_nonneg (number_nn _ _ _) (by positivity)

def distortion (D : ℝ) := D * |log (1-Rates.slope)|

lemma inverse_sandwich (hs : n ≤ S) (h : S ∈ slots D n) :
    entropyScale n * exp (-distortion D) ≤ (wordMass n S)⁻¹ ∧
    (wordMass n S)⁻¹ ≤ entropyScale n * exp (distortion D) := by
  have hd : |-((S:ℝ)-log 3/log 2*n)*log (1-Rates.slope)| ≤ distortion D := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right (in_slots.mp h) (abs_nonneg _)
  rw [entropy_identity hs]
  exact ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp hd).1) (entropy_pos n).le,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (abs_le.mp hd).2) (entropy_pos n).le⟩

lemma number_exact (n S : ℕ) (u : ℝ) :
    number n S u = prob slope (actual n u (S := S)) * (wordMass n S)⁻¹ := by
  rw [fixed_mass (n := n) (fun _ hx => hx.1),mul_assoc,mul_inv_cancel₀
    (wordMass_pos _ _).ne',mul_one]; rfl

lemma density_conversion (n S : ℕ) :
    exp (n*log 3-S*log 2) = (3:ℝ)^n/2^S := by
  rw [exp_sub,exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),
    exp_log (by norm_num : (0:ℝ)<3)]

lemma density_sandwich (D : ℝ) (n : ℕ) (u : ℝ) :
    exp (-(D*log 2))/2*(mass D n u/3^n) ≤ density D n u ∧
    density D n u ≤ exp (D*log 2)/2*(mass D n u/3^n) := by
  have hh (S : ℕ) (h : S ∈ slots D n) :
      exp (-(D*log 2)) ≤ (3:ℝ)^n/2^S ∧ (3:ℝ)^n/2^S ≤ exp (D*log 2) := by
    rw [← density_conversion,exp_le_exp,exp_le_exp]
    exact abs_le.mp (duration_log (in_slots.mp h))
  have he (S : ℕ) : number n S u/2^(S+1) =
      (3^n/(2:ℝ)^S)/2*(number n S u/3^n) := by rw [pow_succ]; field_simp
  unfold mass density
  rw [sum_div,mul_sum,mul_sum]
  constructor <;> apply sum_le_sum <;> intro S h <;> rw [he] <;>
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (number_nn _ _ _) (by positivity)) <;>
    apply div_le_div_of_nonneg_right _ (by norm_num)
  · exact (hh _ h).1
  exact (hh _ h).2

end Band

end
end Collatz.B2
