module

public import Records.SliceBounds

/-! The fixed-duration transfer theorem, with the same relative scale for arbitrary translated intervals. No averaging over the times in the band enters here. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {A : Request} {D α c C δ H t : ℝ} {S n p b : ℕ}

def chargeC (C D : ℝ) := C*(1+2*losses D)

lemma chargeC_pos (hc : 0 < C) (D : ℝ) : 0 < chargeC C D := by
  have := losses_pos D
  unfold chargeC; positivity

lemma Slice.summed (h : Slice A α D c C δ n S p) (b : ℕ) (ht : 0 ≤ t) :
    |A.price p * (bucket A n S p b (actual n t)).card -
      A.Y/N S * Band.number n S t| ≤
      chargeC C D * (A.Y/N S) * Band.size n * err n := by
  have hp := A.price_pos p
  have hc := h.hc
  have hs := Band.size_pos n
  rw [sum_bucket h.hn (h.base.before h.ha h.slot) p b (actual n t) (fun _ hx => hx)]
  conv_lhs =>
    rw [← weight_sum h.base S p,mul_assoc,← mul_sub,abs_mul,abs_of_pos hp,
      sum_mul,← sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (le_trans (abs_sum_le_sum_abs _ _)
    (sum_le_sum fun j _ => h.count b j ht)) hp.le)
  rw [← sum_mul,← mul_sum,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
  unfold chargeC
  have hw := congrArg (fun z => C*z*err n*Band.size n) (weight_sum h.base S p)
  have hu := mul_le_mul_of_nonneg_right h.total (show 0 ≤ C*Band.size n by positivity)
  linarith only [hw,hu]

lemma Slice.summed_tail (h : Slice A α D c C δ n S p) (b : ℕ)
    (ht : 0 ≤ t) (hH : 1 ≤ H) :
    A.price p * (bucket A n S p b (highRecord n t H)).card ≤
      chargeC C D * (A.Y/N S) * Band.size n * H^(-δ) := by
  have hp := A.price_pos p
  have hc := h.hc
  have hs := Band.size_pos n
  have hH' := one_pos.trans_le hH
  have hy := h.base.hy
  have hl := losses_pos D
  rw [sum_bucket h.hn (h.base.before h.ha h.slot) p b (highRecord n t H) (fun _ hx => hx.1)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => h.tail b j ht hH) hp.le)
  rw [← sum_mul,← sum_mul,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have h' : err n ≤ 2 := h.he.trans (by norm_num)
  have hu := h.total.trans (mul_le_mul_of_nonneg_left h' (by positivity))
  have hw := weight_sum h.base S p
  unfold chargeC
  rw [← mul_assoc (A.price p),← mul_assoc (A.price p)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hs.le
  linarith only [congrArg (fun z => C*z) hw,mul_le_mul_of_nonneg_left hu hc.le]

structure Transfer (α D v C δ : ℝ) (n : ℕ) : Prop where
  hn : 0 < n
  valid : ∀ (A : Request) (p : ℕ), A.Valid α D n → A.need n p ≤ v*n →
    ∀ S ∈ Band.slots D n, ∀ (b : ℕ) (t : ℝ), 0 ≤ t →
    |A.price p * (bucket A n S p b (actual n t)).card - A.Y/N S * Band.number n S t| ≤
      C*(A.Y/N S)*Band.size n*err n ∧
    ∀ H : ℝ, 1 ≤ H → A.price p * (bucket A n S p b (highRecord n t H)).card ≤
      C*(A.Y/N S)*Band.size n*H^(-δ)

theorem transfer (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (ha : 0 < α) (hu : α ≤ 1) :
    ∃ v δ : ℝ, 0 < v ∧ 0 < δ ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Transfer α D v C δ n := by
  obtain ⟨c,δ,hc,hδ,h⟩ := laws lines logs ha hu
  refine ⟨min 1 (c/2),δ,by positivity,hδ,?_⟩
  intro D hD
  obtain ⟨C,hC,h₁⟩ := h D hD
  refine ⟨chargeC C D,chargeC_pos hC D,?_⟩
  filter_upwards [h₁,precision hc,err_small one_pos,Scale.x_large 1,
    eventually_gt_atTop 0] with n hh hpr he hx hn
  refine ⟨hn,?_⟩
  intro A p hA hv S hs b t ht
  obtain ⟨ha',hp⟩ := lengths (min_le_left _ _) hv
  obtain ⟨hf,hf'⟩ := hpr A p hA.hy (hv.trans (mul_le_mul_of_nonneg_right
    (min_le_right _ _) (Nat.cast_nonneg _)))
  have hS : Slice A α D c C δ n S p :=
    ⟨hA,ha,hu,hC,hn,he,hs,hh,hp,ha',hf.trans (Scale.unit_lt hx).le,
      total_fee hA hn hx hs hf hf'⟩
  exact ⟨hS.summed b ht,fun _ hH => hS.summed_tail b ht hH⟩

end Starts

end
end Collatz.B2
