module

public import Records.Diminish
public import Records.Fast

/-! A uniform estimate at each later depth, including small depths for which the deterministic comparison has a large constant. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {P : Finset ℕ} {n m k j X : ℕ} {R z δ t H : ℝ}
variable {D a b η : ℝ}

def low (P : Finset ℕ) (j : ℕ) := P.filter (fun X => X < N j)

def downRate (b η δ : ℝ) :=
  min (min (δ*log 2) (log 2)) (min (fastRate b) (dropSpeed b-η*log 2))

def downC (D R : ℝ) := inflation D+2+2*R+2+4

lemma downC_pos (D : ℝ) (hR : 0 < R) : 0 < downC D R := by
  have := inflation_pos D
  unfold downC; positivity

lemma downRate_pos (hδ : 0 < δ) (hl : log 3/log 2+η < b) (hb : b < 2) :
    0 < downRate b η δ := by
  have h₁ := fastRate_pos hb
  have h₂ := log2
  have h₃ : 0 < dropSpeed b-η*log 2 := by
    unfold dropSpeed
    linarith only [(div_lt_iff₀ h₂).mp (show log 3/log 2 < b-η by linarith)]
  unfold downRate; positivity

lemma power_two (j : ℕ) : (N j:ℝ) = exp (log 2*j) := by
  rw [mul_comm,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  simp only [N,Nat.cast_pow,Nat.cast_ofNat]

lemma Law.low_partial (h : Law P n m z R δ) (hm : a*j ≤ m) :
    ((Starts.low P j).card:ℝ) ≤ 2*exp (-((a-1)*log 2)*j)*P.card := by
  have hs : Starts.low P j ⊆ range (N j) :=
    fun X hx => mem_range.mpr (mem_filter.mp hx).2
  have hu := mul_le_mul_of_nonneg_left h.many (exp_pos (-((a-1)*log 2)*j)).le
  apply le_trans (Nat.cast_le.mpr (card_le_card hs))
  rw [card_range,power_two]
  rw [power_two,← exp_add] at hu
  apply le_trans (b := exp (-((a-1)*log 2)*j+log 2*m))
  · apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hm log2.le]
  exact hu.trans (le_of_eq (by ring))

lemma Law.low (h : Law P n m z R δ) (hm : 2*j ≤ m) :
    ((Starts.low P j).card:ℝ) ≤ 2*exp (-log 2*j)*P.card := by
  have h₂ : (2:ℝ)*j ≤ m := by exact_mod_cast hm
  simpa only [show (2:ℝ)-1 = 1 by norm_num,one_mul] using h.low_partial h₂

lemma Law.large (h : Law P n m z R δ) (j : ℕ) :
    ((above P n (N j)).card:ℝ) ≤ 2*R*exp (-(δ*log 2)*j)*P.card := by
  have he : (1:ℝ) ≤ N j := by exact_mod_cast (N_pos j)
  apply (h.high he).trans
  rw [power_two,← Real.exp_mul]
  exact le_of_eq (by ring_nf)

lemma slower {r q : ℝ} (hr : r ≤ q) (j : ℕ) :
    exp (-q*j) ≤ exp (-r*j) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _))

def partialRate (a b η δ : ℝ) :=
  min (min (δ*log 2) ((a-1)*log 2)) (min (fastRate (charged a b)) (dropSpeed b-η*log 2))

lemma partialRate_pos (hδ : 0 < δ) (hl : log 3/log 2+η < b)
    (hb : b < 2) (ha : 1 < a) (hg : b < 1+a/2) :
    0 < partialRate a b η δ := by
  have h₁ := fastRate_pos (charged_lt hb hg)
  have h₂ := log2
  have h₃ : 0 < dropSpeed b-η*log 2 := by
    unfold dropSpeed
    linarith only [(div_lt_iff₀ h₂).mp (show log 3/log 2 < b-η by linarith)]
  have := sub_pos.mpr ha
  unfold partialRate; positivity

lemma partialRate_two (hb : b < 2) : partialRate 2 b η δ = downRate b η δ := by
  rw [partialRate,charged_two hb,show (2:ℝ)-1 = 1 by norm_num,one_mul]
  rfl

lemma Law.drop_partial (h : Law P n m z R δ)
    (hx : ∀ X ∈ P, X%2=1 ∧ time n X ∈ Band.slots D n)
    (hj : 0 < j) (hm : a*j ≤ m) (h₀ : 0 ≤ b) (hb : b < 2) (hg : b < 1+a/2) (η : ℝ) :
    ((P.filter (fail η n j)).card:ℝ) ≤ downC D R * exp (-partialRate a b η δ*j)*P.card := by
  have hr := h.const
  have hi := inflation_pos D
  have h₁ : partialRate a b η δ ≤ δ*log 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : partialRate a b η δ ≤ (a-1)*log 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : partialRate a b η δ ≤ fastRate (charged a b) := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : partialRate a b η δ ≤ dropSpeed b-η*log 2 := (min_le_right _ _).trans (min_le_right _ _)
  by_cases he : 1 ≤ (inflation D+2) * exp (-(dropSpeed b-η*log 2)*j)
  · apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
    apply le_mul_of_one_le_left (Nat.cast_nonneg _)
    exact he.trans (mul_le_mul (by unfold downC; linarith) (slower h₄ _) (by positivity)
      (downC_pos D hr).le)
  have hu : P.filter (fail η n j) ⊆
      above P n (N j) ∪ Starts.low P j ∪ Starts.fast P b n j := by
    intro X hp
    obtain ⟨ha,hf⟩ := mem_filter.mp hp
    rw [mem_union,mem_union]
    rcases lt_or_ge (N j:ℝ) (intercept n X) with hh|hh
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨ha,hh⟩))
    rcases lt_or_ge X (N j) with hl|hl
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨ha,hl⟩))
    rcases lt_or_ge (time j (U^[n] X):ℝ) (b*j) with ht|ht
    · exact Or.inr (mem_filter.mpr ⟨ha,ht⟩)
    exact (he (if_fail (hx _ ha).1 (hx _ ha).2 hl hh hb ht hf)).elim
  apply le_trans (Nat.cast_le.mpr ((card_le_card hu).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))))
  rw [Nat.cast_add,Nat.cast_add]
  apply (add_le_add (add_le_add (h.large j) (h.low_partial hm)) (h.fast_partial
    (fun _ h' => (hx _ h').1) hj hm h₀ hb hg)).trans
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (slower h₁ j) (by positivity)) (mul_le_mul_of_nonneg_left
    (slower h₂ j) (by positivity))) (mul_le_mul_of_nonneg_left (slower h₃ j) (by positivity)))
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold downC; linarith) (exp_pos _).le

lemma Law.drop_one (h : Law P n m z R δ)
    (hx : ∀ X ∈ P, X%2=1 ∧ time n X ∈ Band.slots D n)
    (hj : 0 < j) (hm : 2*j ≤ m) (h₀ : 0 ≤ b) (hb : b < 2) (η : ℝ) :
    ((P.filter (fail η n j)).card:ℝ) ≤ downC D R * exp (-downRate b η δ*j)*P.card := by
  have h₂ : (2:ℝ)*j ≤ m := by exact_mod_cast hm
  simpa only [partialRate_two hb] using
    h.drop_partial hx hj h₂ h₀ hb (by linarith) η

end Starts

end
end Collatz.B2
