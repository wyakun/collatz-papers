module

public import Records.Plunge

/-! Uniform estimates beyond a fixed power of n. Only the local survival bound is used in this range. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Tails
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

open Rees
open GapLaw (radius)
variable {α K c D B C κ σ P U δ : ℝ} {n S L m r : ℕ} {cs : List Cut}

lemma db_lower (hn : 0 < n) : exp (-2*log n) ≤ 25*db n := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := Band.shift_poly 0 n
  have hd := decay_pos n
  have hh : 1 ≤ ((n:ℝ)+4)^2 * db n := by
    rw [Nat.zero_add] at h
    exact le_trans (by simp [Collatz.Bridge.decay,rt]) h
  have hu : (n:ℝ)+4 ≤ 5*n := by linarith
  apply le_trans (b := 1/(n:ℝ)^2)
  · rw [neg_mul,exp_neg,two_mul,exp_add,exp_log (by positivity),one_div,pow_two]
  rw [div_le_iff₀ (by positivity)]
  apply hh.trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) hd.le).trans
  exact le_of_eq (by ring)

lemma unit_le (hn : 0 < n) (hδ : δ * U ≤ log n) :
    Scale.unit n ≤ 25*db n*exp (-δ*U) := by
  rw [Scale.unit,Scale.x,show -3*log n = -2*log n + -log n by ring,exp_add]
  exact mul_le_mul (db_lower hn) (exp_le_exp.mpr (by linarith))
    (exp_pos _).le (by have := decay_pos n; positivity)

def scaleSlope (L : ℕ) := 1/(2*L*log 3:ℝ)

lemma scale_pos (hl : 0 < L) : 0 < scaleSlope L :=
  div_pos one_pos (mul_pos (by positivity) Band.log3)

lemma threshold (hn : 0 < n) (hl : 0 < L) (hs : (S:ℝ) ≤ 3*n)
    (hx : log 3 + log 3*(D+L) ≤ log n) (hu : 4*log n ≤ U) :
    S*exp (log 3*(D+L*(scaleSlope L*U+1))) ≤ exp U := by
  apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
  have he : (3:ℝ)*n = exp (log 3 + log n) := by
    rw [exp_add,exp_log (by norm_num : (0:ℝ)<3),exp_log (by positivity)]
  have ht : log 3 * L * scaleSlope L = 1/2 := by
    have := Band.log3
    unfold scaleSlope
    field_simp
  rw [he,← exp_add,exp_le_exp]
  linarith only [congrArg (fun z => z*U) ht,hx,hu]

lemma power_budget (hn : 0 < n) (hσ : 0 < σ) (hP : 8/σ ≤ P)
    (hu : P*log n ≤ U) (hδ : δ ≤ σ/2) :
    (n:ℝ)^2*exp (-σ*U) ≤ 25*db n*exp (-δ*U) := by
  have hx := log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  have ht := (mul_le_mul_of_nonneg_right hP hx).trans hu
  rw [div_mul_eq_mul_div,div_le_iff₀ hσ] at ht
  have hU : 0 ≤ U := le_trans (by positivity : 0 ≤ 8/σ*log n)
    ((mul_le_mul_of_nonneg_right hP hx).trans hu)
  apply le_trans _ (mul_le_mul_of_nonneg_right (db_lower hn) (exp_pos _).le)
  have he : (n:ℝ)^2 = exp (2*log n) := by rw [two_mul,exp_add,exp_log (by positivity),pow_two]
  rw [he,← exp_add,← exp_add,exp_le_exp]
  linarith only [ht,mul_le_mul_of_nonneg_right hδ hU]

lemma block_length (hα : 0 < α) (hs : (S:ℝ) ≤ 3*n) (hn : 16 ≤ α*n) :
    S ≤ ⌈48/α⌉₊ * ⌊α*n/8⌋₊ := by
  have he : (48/α:ℝ) ≤ ⌈48/α⌉₊ := Nat.le_ceil _
  have hm : α*n/16 ≤ (⌊α*n/8⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (α*n/8)]
  have hu := mul_le_mul he hm (by positivity) (by positivity)
  rw [show 48/α*(α*n/16)=(3:ℝ)*n by field_simp; ring] at hu
  exact_mod_cast hs.trans hu

lemma absorb_plunge (hn : 0 < n) (hs : (S:ℝ) ≤ 3*n) (hC : 0 < C)
    (hw : 0 ≤ volume cs) (hc : cs.length ≤ r)
    (hp : (n:ℝ)^2*exp (-κ*scaleSlope L*U) ≤ 25*db n*exp (-δ*U)) :
    ((S:ℝ)+1)*(3^cs.length * volume cs * (C*(1+S)*exp (-κ*(scaleSlope L*U)))) ≤
      400*3^r*C * volume cs * db n * exp (-δ*U) := by
  have hh : (S:ℝ)+1 ≤ 4*n := by linarith [show (1:ℝ)≤n by exact_mod_cast hn]
  apply le_trans (b := (4*n)*(3^r * volume cs * (C*(4*n)*exp (-κ*(scaleSlope L*U)))))
  · gcongr
    · norm_num
    linarith
  rw [← mul_assoc (-κ) (scaleSlope L)]
  apply le_trans _ ((mul_le_mul_of_nonneg_left hp (show 0 ≤ 16*3^r*C*volume cs by positivity)).trans _)
  · exact le_of_eq (by ring)
  exact le_of_eq (by ring)

end Tails

end
end Collatz.B2
