module

public import Collatz.Reversal.Comparison

/-!
# Reversal error after exposing one bit
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

variable {q u : ℝ} {d b z t : ℕ}

lemma distance_closed (hq : Bias q) (hu : u ≤ 0) (d b z t : ℕ) :
    distanceSum q u d b z t = 0 := by
  simp [distanceSum,passedMass,cross_closed q hu,psi_closed hq hu]

theorem passed_step (hd : 0 < d) (hb : bar t+(b+1) ≤ t) (hz : bar t+(z+1) ≤ t)
    (hu : 0 < u) (q : ℝ) (k : ℕ) :
    passedMass q u d b z t k =
      q*passedMass q (u+slope-1) d (b+1) z t k +
      (1-q)*passedMass q (u+slope) d (b+1) (z+1) t k := by
  unfold passedMass
  split
  · rename_i h
    have hk := (stop_iff hd).mp h
    have h₁ : Fluctuations.target z t = Fluctuations.target (z+1) t + 1 := by
      unfold Fluctuations.target
      omega
    have h₂ : t-d*k-b = t-d*k-(b+1)+1 := by omega
    rw [h₁,h₂,cross_step q hu]
  simp

lemma abs_split (hq : Bias q) (x y : ℝ) :
    |q*x+(1-q)*y| ≤ q*|x| + (1-q)*|y| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hq.1,abs_of_pos hq.compl.1]

theorem error_step (hq : Bias q) (hd : 0 < d) (hb : bar t+(b+1) ≤ t)
    (hz : bar t+(z+1) ≤ t) (he : Summable (expected q d t)) (hu : 0 < u) :
    distanceSum q u d b z t ≤
      q*distanceSum q (u+slope-1) d (b+1) z t +
      (1-q)*distanceSum q (u+slope) d (b+1) (z+1) t := by
  have h₁ := (error_sum he (u+slope-1) (b+1) z).mul_left q
  have h₂ := (error_sum he (u+slope) (b+1) (z+1)).mul_left (1-q)
  unfold distanceSum
  rw [← tsum_mul_left,← tsum_mul_left,← h₁.tsum_add h₂]
  refine (error_sum he u b z).tsum_le_tsum (fun k => ?_) (h₁.add h₂)
  rw [passed_step hd hb hz hu,psi_step hq hu]
  convert abs_split hq
    (passedMass q (u+slope-1) d (b+1) z t k - expected q d t k * psi q (u+slope-1))
    (passedMass q (u+slope) d (b+1) (z+1) t k - expected q d t k * psi q (u+slope))
      using 2
  ring

end

end Collatz.Reversal
