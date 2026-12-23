module

public import Collatz.SquareProfile.Normalize

/-!
# Contraction under marginals and distance from the product of actual marginals
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t k h : ℕ}

variable {I J : Type*} {a a' : I → ℝ} {b b' : J → ℝ} {f g : I × J → ℝ}

def first (f : I × J → ℝ) (i : I) := ∑' j, f (i,j)

def second (f : I × J → ℝ) (j : J) := ∑' i, f (i,j)

def tensor (a : I → ℝ) (b : J → ℝ) (z : I × J) := a z.1 * b z.2

lemma first_sum (hf : Summable f) : Summable (first f) := hf.prod

lemma second_sum (hf : Summable f) : Summable (second f) := hf.prod_symm.prod

lemma first_mass (hf : Summable f) : total (first f) = total f := hf.tsum_prod.symm

lemma second_mass (hf : Summable f) : total (second f) = total f :=
  hf.prod_symm.tsum_prod.symm.trans ((Equiv.prodComm J I).tsum_eq f)

lemma first_gap (hf : Summable f) (hg : Summable g) : gap (first f) (first g) ≤ gap f g := by
  rw [gap,gap,(hf.sub hg).abs.tsum_prod]
  apply (hf.prod.sub hg.prod).abs.tsum_le_tsum _ (hf.sub hg).abs.prod
  intro i
  exact mass_gap (hf.prod_factor i) (hg.prod_factor i)

lemma second_gap (hf : Summable f) (hg : Summable g) : gap (second f) (second g) ≤ gap f g := by
  apply (first_gap hf.prod_symm hg.prod_symm).trans
  exact le_of_eq ((Equiv.prodComm J I).tsum_eq (fun z => |f z - g z|))

lemma tensor_sum (ha : Summable a) (hb : Summable b) : Summable (tensor a b) := by
  apply Summable.of_norm_bounded (ha.abs.mul_of_nonneg hb.abs
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _))
  intro z
  simp only [tensor,Real.norm_eq_abs,abs_mul,le_refl]

lemma first_tensor (a : I → ℝ) (hb : total b = 1) : first (tensor a b) = a := by
  funext i
  simp only [first,tensor,tsum_mul_left]
  change a i * total b = a i
  rw [hb,mul_one]

lemma second_tensor (ha : total a = 1) (b : J → ℝ) : second (tensor a b) = b := by
  funext j
  simp only [second,tensor,tsum_mul_right]
  change total a * b j = b j
  rw [ha,one_mul]

lemma tensor_left (ha : Summable a) (ha' : Summable a') (hb : Summable b)
    (hb' : ∀ j, 0 ≤ b j) (hm : total b = 1) :
    gap (tensor a b) (tensor a' b) = gap a a' := by
  rw [gap,((tensor_sum ha hb).sub (tensor_sum ha' hb)).abs.tsum_prod]
  unfold total at hm
  simp only [tensor,← sub_mul,abs_mul,abs_of_nonneg (hb' _),tsum_mul_left,hm,mul_one,gap]

lemma tensor_right (ha : Summable a) (hb : Summable b) (hb' : Summable b')
    (ha' : ∀ i, 0 ≤ a i) (hm : total a = 1) :
    gap (tensor a b) (tensor a b') = gap b b' := by
  rw [gap,((tensor_sum ha hb).sub (tensor_sum ha hb')).abs.tsum_prod]
  unfold total at hm
  simp only [tensor,← mul_sub,abs_mul,abs_of_nonneg (ha' _),tsum_mul_left,tsum_mul_right,
    hm,one_mul,gap]

theorem independence_gap (hf : Summable f) (hf' : ∀ z, 0 ≤ f z) (hf₁ : total f = 1)
    (ha : Summable a) (ha' : ∀ i, 0 ≤ a i) (ha₁ : total a = 1)
    (hb : Summable b) (hb₁ : total b = 1) :
    gap f (tensor (first f) (second f)) ≤ 3 * gap f (tensor a b) := by
  have hx := first_sum hf
  have hy := second_sum hf
  have hy' (j : J) : 0 ≤ second f j := tsum_nonneg fun i => hf' _
  have ht := tensor_sum ha hb
  have h₁ := first_gap hf ht
  have h₂ := second_gap hf ht
  rw [first_tensor _ hb₁] at h₁
  rw [second_tensor ha₁] at h₂
  have h₃ := gap_triangle hf ht (tensor_sum hx hy)
  have h₄ := gap_triangle ht (tensor_sum ha hy) (tensor_sum hx hy)
  rw [tensor_right ha hb hy ha' ha₁,tensor_left ha hx hy hy' ((second_mass hf).trans hf₁)] at h₄
  have hg : gap a (first f) = gap (first f) a := tsum_congr fun _ => abs_sub_comm _ _
  have hh : gap b (second f) = gap (second f) b := tsum_congr fun _ => abs_sub_comm _ _
  rw [hg,hh] at h₄
  linarith only [h₁,h₂,h₃,h₄]

end

end Collatz.SquareProfile
