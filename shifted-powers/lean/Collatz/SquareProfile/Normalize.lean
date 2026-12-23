module

public import Collatz.SquareProfile.Totals

/-!
# Conditioning a discrete law in the sum of absolute differences
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t k h : ℕ}

variable {I : Type*} {f g u : I → ℝ}

def total (f : I → ℝ) := ∑' i, f i

def normalized (f : I → ℝ) (i : I) := f i / total f

def gap (f g : I → ℝ) := ∑' i, |f i - g i|

lemma gap_nonneg (f g : I → ℝ) : 0 ≤ gap f g := tsum_nonneg fun _ => abs_nonneg _

lemma gap_triangle (hf : Summable f) (hg : Summable g) (hu : Summable u) :
    gap f u ≤ gap f g + gap g u := by
  rw [gap,gap,gap,← (hf.sub hg).abs.tsum_add (hg.sub hu).abs]
  exact (hf.sub hu).abs.tsum_le_tsum (fun i => abs_sub_le _ _ _) ((hf.sub hg).abs.add
    (hg.sub hu).abs)

lemma mass_gap (hf : Summable f) (hg : Summable g) : |total f - total g| ≤ gap f g := by
  rw [total,total,← hf.tsum_sub hg]
  simpa only [Real.norm_eq_abs,gap] using norm_tsum_le_tsum_norm (hf.sub hg).norm

lemma norm_sum (hf : Summable f) : Summable (normalized f) := hf.div_const _

lemma norm_nonneg (hf : ∀ i, 0 ≤ f i) (i : I) : 0 ≤ normalized f i :=
  div_nonneg (hf i) (tsum_nonneg hf)

lemma norm_total (hp : 0 < total f) : total (normalized f) = 1 := by
  unfold total normalized
  rw [tsum_div_const]
  exact div_self hp.ne'

theorem normalization_gap (hf : Summable f) (hg : Summable g) (hf' : ∀ i, 0 ≤ f i)
    (hp : 0 < total f) {b : ℝ} (hb : 0 < b) (hq : b ≤ total g) :
    gap (normalized f) (normalized g) ≤ (2 / b) * gap f g := by
  have hq' := hb.trans_le hq
  have hF := norm_sum hf
  have hG := norm_sum hg
  have he (i : I) :
      b * |normalized f i - normalized g i| ≤
        |f i - g i| + normalized f i * gap f g := by
    apply (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans
    rw [← abs_of_pos hq',← abs_mul]
    have heq : total g * (normalized f i - normalized g i) =
        f i - g i + normalized f i * (total g - total f) := by
      unfold normalized
      field_simp
      ring
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (norm_nonneg hf' i), abs_sub_comm (total g)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mass_gap hf hg) (norm_nonneg hf' _))
  have hh := ((hF.sub hG).abs.mul_left b).tsum_le_tsum he
    ((hf.sub hg).abs.add (hF.mul_right _))
  rw [tsum_mul_left,(hf.sub hg).abs.tsum_add (hF.mul_right _),tsum_mul_right] at hh
  change b * gap (normalized f) (normalized g) ≤ gap f g + total (normalized f) * gap f g at hh
  rw [norm_total hp,one_mul] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith only [hh]

end

end Collatz.SquareProfile
