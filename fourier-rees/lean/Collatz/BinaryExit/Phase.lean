module

public import Collatz.BinaryExit.Division

/-!
# Forcing white points from binary digits
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {t u K j q z : ℕ} {X k : ℤ}

/-- There is room for any future of at most K pairs. -/
def Tiny (X : ℤ) (u K q : ℕ) : Prop :=
  100000 * |X| * 3^(q+2*K) ≤ 3^u

lemma tiny_later (h : Tiny X u K q) {b : ℕ} (hb : b ≤ 2*K) (hx : X ≠ 0) :
    q+b ≤ u ∧ 100000 * |X| ≤ 3^(u-(q+b)) := by
  have ha : 1 ≤ 100000 * |X| := by have := abs_pos.mpr hx; omega
  have hl : 100000 * |X| * 3^(q+b) ≤ 3^u :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 3)
      (Nat.add_le_add_left hb q)) (by omega)).trans h
  have hq : q+b ≤ u := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ) < 3)).mp
    exact (le_mul_of_one_le_left (by positivity) ha).trans hl
  refine ⟨hq,le_of_mul_le_mul_right ?_ (by positivity : 0 < (3:ℤ)^(q+b))⟩
  rw [← pow_add,Nat.sub_add_cancel hq]
  exact hl

lemma real_query {b : ℕ} {N U w : ℤ}
    (he : X + 3^u*(z:ℤ) = 4^(j+1)*(U + N*w))
    (hq : q+b ≤ u) (hN : N = 3^(u-(q+b))) :
    Digits.query z b j q - w = (U:ℝ)/N - (X:ℝ)/(4^(j+1)*N) := by
  have hn : 0 < (N:ℝ) := by rw [hN]; positivity
  have hi : (3:ℤ)^u = N*3^(q+b) := by rw [hN,← pow_add,Nat.sub_add_cancel hq]
  rw [hi] at he
  have he' := congrArg (fun a : ℤ => (a:ℝ)) he
  rw [Digits.query]
  push_cast at he' ⊢
  field_simp
  linarith only [he']

lemma white_of_hit {g : Grid} {b : ℕ} (hg : ∀ i, g.gain i = 4)
    (hx : g.num k 0 = 4^t * X) (hx' : X ≠ 0)
    (hz : (4:ℤ)^(K+1) ∣ X + 3^u*(z:ℤ)) (hj : j ≤ K)
    (ha : g.A (t+1+j) = 3^(u-(q+b))) (hb : b ≤ 2*K)
    (h : Tiny X u K q) (hs : Digits.success δ (Digits.query z b j q)) :
    White g k (t+1+j) := by
  obtain ⟨w,hw⟩ := quotient hg hx hz hj ha
  obtain ⟨hq,hu⟩ := tiny_later h hb hx'
  rw [← ha] at hw hu
  have he := real_query (u:=u) (q:=q) (b:=b) (j:=j) hw hq ha
  have hn := (g.powers (t+1+j) 0).pos.1
  have hf : |(X:ℝ)/(4^(j+1)*g.A (t+1+j))| ≤ δ := by
    rw [Precision.δ,abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)^(j+1)*g.A (t+1+j)),
      le_div_iff₀' (by norm_num : (0:ℝ)<100000)]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact le_trans (by exact_mod_cast hu)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  unfold Digits.success at hs
  have hy := hs.trans_le (round_le _ w)
  rw [he] at hy
  rw [White,RunCost.whiteAt,decide_eq_true_eq,RunCost.phase]
  linarith only [hf,hy.trans_le (abs_sub _ _)]

end

end Collatz.BinaryExit
