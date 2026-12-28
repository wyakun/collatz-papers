module

public import Weights.Variation

/-! Only this application needs the two arithmetic theorems in the old-label estimate of the critical-band paper. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Histories
variable {c C : ℝ} {n : ℕ}

def enhanced (n : ℕ) := (n+1:ℝ)*orderAt 1 n

lemma enhanced_pos (n : ℕ) : 0 < enhanced n :=
  mul_pos (by positivity) (orderAt_pos _ _)

lemma enhanced_eq (n : ℕ) : enhanced n = Energy.lambda^n/rt n := by
  rw [enhanced,order_one,← Energy.densityScale_eq,Energy.scale_eq]

lemma old_estimate (lines : Subspace.External.Schlickewei23) (logs : Separation.External.BLS) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c*enhanced n ≤ Histories.loss n := by
  obtain ⟨a,ha,h⟩ := Energy.table_gain lines logs
  refine ⟨a,ha,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n h₁ hn
  rw [← balance_loss hn,enhanced_eq]
  apply le_trans _ h₁.2
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (pow_nonneg Energy.lambda_pos.le _) (by positivity)
      (sqrt_le_sqrt (by linarith : (n:ℝ) ≤ n+1))) ha.le

structure Decrease (c K : ℝ) (n : ℕ) : Prop where
  strict : board (n+1) < board n
  signed : board n - board (n+1) = Histories.loss n - births n
  relative : (n+1:ℝ)*births n ≤ K * Histories.loss n
  uniform : ∀ f, Later n f →
    c * enhanced n ≤ board n - (∑' x, f x) ∧
    board n - (∑' x, f x) ≤ normDiff (mass n) f ∧
    (n+1:ℝ) * (normDiff (mass n) f - (board n - (∑' x, f x))) ≤ K * (board n - (∑' x, f x))

lemma future_relative (hc : 0 < c) (hC : 0 < C) (h : future n ≤ C*orderAt 1 n)
    {D : ℝ} (hd : c*enhanced n ≤ D) : (n+1:ℝ)*future n ≤ C/c * D := by
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n+1:ℝ))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C/c))
  exact le_of_eq (by unfold enhanced; field_simp)

lemma eventually_falls (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, future n ≤ C * orderAt 1 n ∧ c * enhanced n ≤ Histories.loss n) :
    ∀ᶠ n : ℕ in atTop, c/2 * enhanced n ≤ board n - board (n+1) ∧ board (n+1) < board n := by
  filter_upwards [h,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*C/c))]
    with n h₁ h₂
  have h₃ : C ≤ c/2*(n+1:ℝ) := by
    rw [div_le_iff₀ hc] at h₂
    linarith
  have hh := mul_le_mul_of_nonneg_right h₃ (orderAt_pos 1 n).le
  rw [mul_assoc,← enhanced] at hh
  have hu : c/2 * enhanced n ≤ board n - board (n+1) := by
    linarith only [balance n,h₁.1,h₁.2,hh,future_lower n]
  exact ⟨hu,sub_pos.mp (lt_of_lt_of_le (mul_pos (by positivity) (enhanced_pos _)) hu)⟩

theorem total_decrease (cert : Grid.Certificate) (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ n in atTop, Decrease c K n := by
  obtain ⟨_,C,_,hC,H⟩ := all_births cert
  obtain ⟨c,hc,h⟩ := old_estimate lines logs
  have hf := eventually_falls (C := C) hc ((H.and h).mono fun _ a => ⟨a.1.2.2,a.2⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  refine ⟨c/2,2*(C/(c/2)),by positivity,by positivity,?_⟩
  filter_upwards [H,h,eventually_ge_atTop N] with n h₁ h₂ hn
  obtain ⟨hd,ht⟩ := hN n hn
  have hx {D : ℝ} := future_relative (D := D) (by positivity : 0 < c/2) hC h₁.2.2
  refine ⟨ht,by linarith only [balance n],?_,?_⟩
  · have hv := hx (show c/2*enhanced n ≤ Histories.loss n by
      exact (mul_le_mul_of_nonneg_right (by linarith) (enhanced_pos _).le).trans h₂)
    linarith only [hv,mul_le_mul_of_nonneg_left (births_nn n) (by positivity : 0 ≤ (n+1:ℝ)),
      mul_le_mul_of_nonneg_left h₁.2.1 (by positivity : 0 ≤ (n+1:ℝ))]
  intro f hh
  have hm := later_le hh (fun j hj => (hN j (hn.trans hj)).2.le)
  have he := hd.trans (sub_le_sub_left hm (board n))
  obtain ⟨hb,hu⟩ := norm_control n hh
  refine ⟨he,hb,?_⟩
  linarith only [hx he,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n+1:ℝ))]

end
end Collatz.Weights
