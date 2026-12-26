module

public import Records.Coefficient
public import Records.Layers

/-! First use of the finite layer-cake inequality. Integrating the record test gives a uniform estimate for every sufficiently long initial interval. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

def score (n S X : ℕ) := if X ∈ base n S then margin n X else 0
def discrepancy (n S X : ℕ) := score n S X - mean n S
def signed (S L X : ℕ) : ℝ := (if X < L then 1 else 0) - L/(N (S+1):ℝ)
def errorUnit (C : ℝ) (n S : ℕ) := C * Band.size n * err n / N (S+1)

lemma error_nn (hc : 0 ≤ C) (n S : ℕ) : 0 ≤ errorUnit C n S :=
  div_nonneg (mul_nonneg (mul_nonneg hc (Band.size_pos _).le) (err_nonneg _)) (N_real _).le

lemma blank_weight (a y : ℝ) (S : ℕ) :
    unitWeight (blank a y) S = y/N (S+1) := by
  rw [unitWeight,blank_price]
  simp only [blank,N,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma from_zero (hn : 0 < n) (hl : L ≤ N (S+1)) (t : ℝ) :
    (allStarts n S t).filter (fun X => X < L) = frame (blank 0 L) n S t := by
  ext X
  rw [mem_filter,all_iff hn,mem_frame hn,blank_iff,zero_add,
    and_iff_right (Nat.cast_nonneg X),Nat.cast_lt]
  exact ⟨fun ⟨⟨_,h⟩,he⟩ => ⟨he,h⟩,fun h => ⟨⟨h.1.trans_le hl,h.2⟩,h.1⟩⟩

lemma signed_sum (hn : 0 < n) (hl : L ≤ N (S+1)) (t : ℝ) :
    ∑ X ∈ allStarts n S t, signed S L X =
    ((frame (blank 0 L) n S t).card:ℝ) - L/(N (S+1):ℝ)*Band.number n S t := by
  unfold signed
  rw [sum_sub_distrib,← sum_filter,from_zero hn hl,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,least_count hn]
  ring

lemma range_score (n S L : ℕ) : ∑ X ∈ range L, score n S X =
    ∑ X ∈ base n S, (if X < L then 1 else 0) * margin n X := by
  simp only [score,ite_mul,one_mul,zero_mul,← sum_filter]
  have he : (range L).filter (fun X => X ∈ base n S) =
      (base n S).filter (fun X => X < L) := by ext; simp [and_comm]
  rw [he]

lemma signed_weighted (n S L : ℕ) :
    ∑ X ∈ range L, discrepancy n S X = ∑ X ∈ base n S, signed S L X * margin n X := by
  simp only [discrepancy,signed,sub_mul,sum_sub_distrib,range_score,sum_const,card_range,
    nsmul_eq_mul,← mul_sum,mean,total]
  ring

theorem prefix_mass (h : Ready α D v δ u c B C n) (hs : S ∈ Band.slots D n)
    (hl : 0 < L) (hu : L ≤ N (S+1)) (hp : (blank 0 L).need n 1 ≤ v*n) :
    |∑ X ∈ range L, discrepancy n S X| ≤ L * errorUnit C n S := by
  have hn := h.valid.hn
  have he := error_nn h.hC.le n S
  have he' : 0 ≤ (L:ℝ) * errorUnit C n S := by positivity
  rw [signed_weighted]
  apply le_trans _ (mul_le_of_le_one_left he' (by norm_num : (1:ℝ)/3 ≤ 1))
  apply layers (by norm_num) he' (fun X _ => ⟨margin_nn _ _,margin_le_third hn X⟩)
  intro t ht _
  rw [margin_filter hn ht.le,signed_sum hn hu]
  have hh := (h.valid.slice (m := 0) (blank_valid (a := 0) le_rfl
    (by exact_mod_cast hl)) hp hs 1 ht.le).1
  rw [blank_weight,show (N 0:ℝ)=1 by simp [N],one_mul] at hh
  exact hh.trans (le_of_eq (by unfold errorUnit; ring))

end Energy

end
end Collatz.B2
