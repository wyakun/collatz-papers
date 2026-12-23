module

public import Collatz.Fluctuations.Taylor

/-!
# Typical deviations of order the square root of the length
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

variable {q : ℝ} {I : Type*} {F : Filter I} {n k l : I → ℕ} {u : ℝ}

def distance (q : ℝ) (n k : ℕ) := ((k:ℝ)-n*q)/√n

def shift (q : ℝ) (n k : ℕ) := ((k:ℝ)/n-q)/q

lemma split_log (hq : 0 < q) {n k : ℕ} (hn : 0 < n) :
    (k:ℝ) * log (n*q/k) + ((k:ℝ)-n*q) =
      distance q n k ^ 2 / q * curvature (shift q n k) := by
  have h₁ : 1+shift q n k = (n*q/k)⁻¹ := by unfold shift; field_simp; ring
  have h₂ := curvature_eq (shift q n k)
  rw [h₁,log_inv] at h₂
  have h₃ : distance q n k ^ 2 / q = n*q*(shift q n k)^2 := by
    rw [distance,div_pow,Real.sq_sqrt (by positivity),shift]
    field_simp
  rw [h₃,mul_assoc,← h₂,shift]
  field_simp
  ring

lemma center_limit (hn : Tendsto n F atTop)
    (h : Tendsto (fun i => distance q (n i) (k i)) F (𝓝 u)) :
    Tendsto (fun i => (k i:ℝ)/n i) F (𝓝 q) := by
  have h₁ := Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hn)
  have h₂ := (h.div_atTop h₁).add_const q
  rw [zero_add] at h₂
  apply h₂.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  change distance q (n i) (k i) / √(n i:ℝ) + q = _
  rw [distance,div_div,← sq,Real.sq_sqrt (by positivity)]
  field_simp
  ring

lemma index_limit (hq : 0 < q) (hn : Tendsto n F atTop)
    (h : Tendsto (fun i => (k i:ℝ)/n i) F (𝓝 q)) : Tendsto k F atTop := by
  have h₁ := (tendsto_natCast_atTop_iff (R := ℝ)).mpr hn
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  apply (h.pos_mul_atTop hq h₁).congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ (by positivity)

lemma side_limit (hq : 0 < q) (hn : Tendsto n F atTop)
    (h : Tendsto (fun i => distance q (n i) (k i)) F (𝓝 u)) :
    Tendsto (fun i => (k i:ℝ) * log (n i*q/k i) + ((k i:ℝ)-n i*q))
      F (𝓝 (u^2/q*(-1/2))) := by
  have h₁ := center_limit hn h
  have hs : Tendsto (fun i => shift q (n i) (k i)) F (𝓝 0) := by
    simpa only [shift,sub_self,zero_div] using (h₁.sub_const q).div_const q
  refine (((h.pow 2).div_const q).mul (curvature_limit.comp hs)).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact (split_log hq hi).symm

end

end Collatz.Fluctuations
