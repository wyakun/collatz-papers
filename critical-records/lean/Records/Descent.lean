module

public import Records.DropOne
public import Records.Lifespan

/-! Cumulative failures of actual descent. No future record condition is imposed on this set. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {P : Finset ℕ} {n m k j X : ℕ} {R z δ t H : ℝ}
variable {D a b η : ℝ}

def failures (P : Finset ℕ) (η : ℝ) (n J k : ℕ) :=
  P.filter fun X => ∃ j, J ≤ j ∧ j ≤ k ∧ fail η n j X

def series (a : ℝ) := 1 / (1 - exp (-a))

lemma series_pos (ha : 0 < a) : 0 < series a :=
  div_pos one_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))

lemma sum_exp (ha : 0 < a) (J L : ℕ) :
    (∑ i ∈ range L, exp (-a*(↑(J+i:ℕ):ℝ))) ≤ series a * exp (-a*J) := by
  have he (i : ℕ) : exp (-a*(↑(J+i:ℕ):ℝ)) = exp (-a)^i * exp (-a*J) := by
    rw [← exp_nat_mul,← exp_add,Nat.cast_add]
    congr 1
    ring
  simp_rw [he]
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply (le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha)))).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

theorem Law.descent_partial (h : Law P n m z R δ)
    (hx : ∀ X ∈ P, X%2=1 ∧ time n X ∈ Band.slots D n)
    (ha : 1 < a) (hm : a*k ≤ m) (h₀ : 0 ≤ b) (hb : b < 2)
    (hg : b < 1+a/2) (hr : 0 < partialRate a b η δ)
    {J : ℕ} (hJ : 0 < J) :
    ((failures P η n J k).card:ℝ) ≤
      downC D R*series (partialRate a b η δ)*exp (-partialRate a b η δ*J)*P.card := by
  let F := fun i => P.filter (fail η n (J+i))
  have hu : failures P η n J k ⊆ (range (k+1-J)).biUnion F := by
    intro X hx
    obtain ⟨hp,j,h₁,h₂,h₃⟩ := mem_filter.mp hx
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h₁
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨hp,h₃⟩⟩
  apply le_trans (Nat.cast_le.mpr ((card_le_card hu).trans card_biUnion_le))
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum (fun i hi => h.drop_partial hx
    (show 0 < J+i by omega) ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (show J+i ≤ k by have := mem_range.mp hi; omega)) (zero_le_one.trans ha.le)).trans hm)
      h₀ hb hg η))
  rw [← sum_mul,← mul_sum,mul_assoc (downC D R) (series _)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (sum_exp hr _ _) (downC_pos D h.const).le

theorem Law.descent (h : Law P n m z R δ)
    (hx : ∀ X ∈ P, X%2=1 ∧ time n X ∈ Band.slots D n)
    (hm : 2*k ≤ m) (h₀ : 0 ≤ b) (hb : b < 2) (hr : 0 < downRate b η δ)
    {J : ℕ} (hJ : 0 < J) :
    ((failures P η n J k).card:ℝ) ≤
      downC D R*series (downRate b η δ)*exp (-downRate b η δ*J)*P.card := by
  have h₂ : (2:ℝ)*k ≤ m := by exact_mod_cast hm
  have hr' : 0 < partialRate 2 b η δ := by rwa [partialRate_two hb]
  simpa only [partialRate_two hb] using
    h.descent_partial hx (by norm_num) h₂ h₀ hb (by linarith) hr' hJ

def pace (η : ℝ) := (log 3/log 2+η+2)/2
def fall (η δ : ℝ) := downRate (pace η) η δ
def fallC (D R η δ : ℝ) := downC D R * series (fall η δ)

lemma pace_nonneg (he : 0 < η) : 0 ≤ pace η := by
  have := log2
  have := log_pos (by norm_num : (1:ℝ)<3)
  unfold pace; positivity

lemma fall_pos (he : η < 2-log 3/log 2) (hd : 0 < δ) : 0 < fall η δ :=
  downRate_pos hd (by unfold pace; linarith) (by unfold pace; linarith)

lemma fallC_pos (D : ℝ) (hr : 0 < R) (he : η < 2-log 3/log 2) (hd : 0 < δ) :
    0 < fallC D R η δ := mul_pos (downC_pos _ hr) (series_pos (fall_pos he hd))

lemma Law.fall (h : Law P n m z R δ)
    (hx : ∀ X ∈ P, X%2=1 ∧ time n X ∈ Band.slots D n)
    (hm : 2*k ≤ m) (he : 0 < η) (he' : η < 2-log 3/log 2) (hd : 0 < δ)
    {J : ℕ} (hJ : 0 < J) :
    ((failures P η n J k).card:ℝ) ≤ fallC D R η δ*exp (-Starts.fall η δ*J)*P.card :=
  h.descent hx hm (pace_nonneg he) (by unfold pace; linarith) (fall_pos he' hd) hJ

/-- Choose the comparison duration halfway between the target and the value
certified by a typical observed prefix even under arbitrary completion. -/
def partialPace (a η : ℝ) := (log 3/log 2+η+1+a/2)/2
def bitRate (a η δ : ℝ) := partialRate a (partialPace a η) η δ

lemma rho_lower : 3/2 < log 3/log 2 := by
  have hi := log_lt_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 < (3:ℝ)^2)
  rw [log_pow,log_pow] at hi
  push_cast at hi
  apply (lt_div_iff₀ log2).mpr
  linarith

lemma pace_bounds (he : 0 < η) (hg : 2*(log 3/log 2+η-1) < a) (ha : a ≤ 2) :
    1 < a ∧ 0 < partialPace a η ∧ log 3/log 2+η < partialPace a η ∧
      partialPace a η < 2 ∧ partialPace a η < 1+a/2 := by
  have := rho_lower
  unfold partialPace
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

lemma bitRate_pos (hd : 0 < δ) (he : 0 < η) (hg : 2*(log 3/log 2+η-1) < a) (ha : a ≤ 2) :
    0 < bitRate a η δ := by
  obtain ⟨h₁,_,h₂,h₃,h₄⟩ := pace_bounds he hg ha
  exact partialRate_pos hd h₂ h₃ h₁ h₄

theorem Law.descent_bits (h : Law P n m z R δ)
    (hx : ∀ X ∈ P, X%2=1 ∧ time n X ∈ Band.slots D n)
    (hd : 0 < δ) (he : 0 < η) (hg : 2*(log 3/log 2+η-1) < a) (ha : a ≤ 2)
    (hm : a*k ≤ m) {J : ℕ} (hJ : 0 < J) :
    ((failures P η n J k).card:ℝ) ≤
      downC D R*series (bitRate a η δ)*exp (-bitRate a η δ*J)*P.card := by
  obtain ⟨h₁,hb,_,h₃,h₄⟩ := pace_bounds he hg ha
  exact h.descent_partial hx h₁ hm hb.le h₃ h₄ (bitRate_pos hd he hg ha) hJ

end Starts

end
end Collatz.B2
