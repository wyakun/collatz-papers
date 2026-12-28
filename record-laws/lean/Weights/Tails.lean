module

public import Weights.Slices

/-! The two signs of the endpoint. All slopes use the same positive depth exponent. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Bridge (decay decay_pos)
variable {n S : ℕ} {c b t a e C k : ℝ}

def oneTail (t c b : ℝ) (n S : ℕ) :=
  ∑ w ∈ wordsAt n S c with b ≤ dip w, price theta ^ S * exp (t*max (distance n S) 0)

def Terminal (a e C : ℝ) :=
  ∀ n S : ℕ, 14 ≤ n → 30 ≤ S → ∀ c b : ℝ,
      prob slope (plunged n c b (S := S)) ≤ C * factor a e (distance n S) b * decay S

lemma oneTail_base (h : Terminal a e C) (hC : 0 < C) (hn : 30 ≤ n) (hs : n ≤ S)
    (c b t : ℝ) :
    oneTail t c b n S ≤ C * decay n *
      exp ((a-P)*distance n S+t*max (distance n S) 0-e*max b (-distance n S)) := by
  have hu : prob slope (plunged n c b (S := S)) ≤
      prob slope (plunged n c (max b (-distance n S)) (S := S)) := by
    apply prob_mono slope_bias
    rintro w ⟨hw,hj⟩
    have ht := dip_end w
    rw [at_level (in_wordsAt.mpr hw)] at ht
    exact ⟨hw,(dip_iff _ _).mp (max_le ((dip_iff _ _).mpr hj) ht)⟩
  rw [oneTail,plunged_price]
  have hp := (hu.trans (h n S (by omega) (hn.trans hs) c (max b (-distance n S)))).trans
    (mul_le_mul_of_nonneg_left (decay_antitone hs)
      (mul_nonneg hC.le (factor_pos _ _ _ _).le))
  apply (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans
  exact le_of_eq (by
    rw [factor,mul_right_comm C, mul_assoc, ← exp_add]
    congr 2
    ring)

def TailBound (e t k C : ℝ) := ∀ n S : ℕ, 30 ≤ n → n ≤ S → ∀ c b : ℝ, 0 ≤ b →
    oneTail t c b n S ≤ C * decay n * exp (-k*|distance n S|) * exp (-e*b)

theorem slices (cert : Grid.Certificate) :
    ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 ≤ t → t < P →
      ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ TailBound e t k C := by
  obtain ⟨u,hu,h⟩ := sharp_endpoint cert
  refine ⟨u/2,by positivity,?_⟩
  intro t ht ht'
  let a := (P-t)/2
  have ha : 0 < a := by unfold a; linarith
  have ha' : a ≤ P := by unfold a; linarith
  obtain ⟨C,hC,h₁⟩ := h a ha ha'
  obtain ⟨D,hD,h₂⟩ := h P P_pos le_rfl
  let k := min a (u/2)
  refine ⟨k,max C D,lt_min ha (by positivity),hC.trans_le (le_max_left _ _),?_⟩
  intro n S hn hs c b hb
  rw [mul_assoc (max C D * decay n),← exp_add]
  have hd := (decay_pos n).le
  rcases le_total 0 (distance n S) with hx|hx
  · apply (oneTail_base h₁ hC hn hs c b t).trans
    apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hd) _
      (exp_pos _).le (mul_nonneg (hC.le.trans (le_max_left _ _)) hd)
    rw [max_eq_left hx,abs_of_nonneg hx,max_eq_left (by linarith : -distance n S ≤ b),
      exp_le_exp]
    have hk := mul_le_mul_of_nonneg_right (show k ≤ a from min_le_left _ _) hx
    unfold a at hk ⊢
    linarith only [hk,mul_nonneg hu.le hb]
  · apply (oneTail_base h₂ hD hn hs c b t).trans
    apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hd) _
      (exp_pos _).le (mul_nonneg (hD.le.trans (le_max_right _ _)) hd)
    rw [max_eq_right hx,abs_of_nonpos hx,exp_le_exp]
    have hk := mul_le_mul_of_nonneg_right (show k ≤ u/2 from min_le_right _ _) (neg_nonneg.mpr hx)
    have hm := mul_le_mul_of_nonneg_left (le_max_left b (-distance n S)) hu.le
    have hm' := mul_le_mul_of_nonneg_left (le_max_right b (-distance n S)) hu.le
    linarith only [hk,hm,hm']

def joint (t e : ℝ) (S : ℕ) (w : Bits S) :=
  price theta ^ S * exp (t*max (level w S) 0 + e*dip w)

lemma joint_row (he : 0 < e) (hC : 0 < C) (h : TailBound e t k C) (hn : 30 ≤ n) (hs : n ≤ S)
    (c : ℝ) : ∑ w ∈ wordsAt n S c, joint t (e/2) S w ≤
      C * decay n * exp (-k*|distance n S|) * exp (e/2) * geom (e/2) := by
  have hd := decay_pos n
  apply exponential_groups _ (fun w => ⌊dip w⌋₊) (by positivity) (by positivity : 0 < e/2)
  intro j
  let f := fun _ : Bits S => price theta ^ S * exp (t*max (distance n S) 0)
  have hp (w : Bits S) : 0 ≤ f w := mul_nonneg (pow_nonneg (price_pos _).le _) (exp_pos _).le
  have ht : (wordsAt n S c).filter (fun w => ⌊dip w⌋₊ = j) ⊆
      (wordsAt n S c).filter (fun w => (j:ℝ) ≤ dip w) := by
    intro w hw
    obtain ⟨ha,rfl⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨ha,Nat.floor_le (dip_pos _)⟩
  apply le_trans (b := ∑ w ∈ wordsAt n S c with ⌊dip w⌋₊ = j, f w * exp (e/2*(j+1)))
  · apply sum_le_sum
    intro w hw
    obtain ⟨ha,hj⟩ := mem_filter.mp hw
    have hl := Nat.lt_floor_add_one (dip w)
    rw [hj] at hl
    unfold joint f
    rw [at_level ha,exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hl.le (by positivity))) (hp w)
  rw [← sum_mul]
  have hb := (sum_le_sum_of_subset_of_nonneg ht (f := f) fun w _ _ => hp w).trans
    (h n S hn hs c j (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [mul_assoc _ (exp (-e*j)),← exp_add,mul_assoc _ (exp (e/2)),← exp_add]
  exact le_of_eq (by congr 2; ring)

end
end Collatz.Weights
