module

public import Weights.Powers
public import Weights.Integer

/-! The actual integer part of the tree is the limit of the finite supports in the critical weighted distance. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 Histories

def weightedChange (s : ℝ) (n x : ℕ) : ℝ :=
  if (x ∈ labels n) ↔ (x:Two) ∈ tree then 0 else (x:ℝ)^(-s)

def disagreement := weightedChange theta

lemma support_eventual (x : ℕ) : ∀ᶠ n : ℕ in atTop, x ∈ labels n ↔ (x:Two) ∈ tree := by
  filter_upwards [stable_mass x] with n hn
  rw [integer_tree,← atom_positive,← mass_pos,hn]

lemma permanent_occurs (x : ℕ) (h : (x:Two) ∈ tree) : occurs x := by
  obtain ⟨n,hn⟩ := (support_eventual x).exists
  exact ⟨n,hn.mpr h⟩

theorem support_of_sum {s : ℝ} (hS : Summable (invLabel s)) :
    Tendsto (fun n => ∑' x, weightedChange s n x) atTop (𝓝 0) := by
  have hl (x : ℕ) : Tendsto (fun n => weightedChange s n x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [support_eventual x] with n hn
    exact (ite_eq_left hn).symm
  have hu (n x : ℕ) : ‖weightedChange s n x‖ ≤ invLabel s x := by
    by_cases hx : occurs x
    · rw [invLabel,ite_eq_left hx,weightedChange]
      split
      · rw [norm_zero]; positivity
      rw [Real.norm_of_nonneg (by positivity)]
    have he : x ∈ labels n ↔ (x:Two) ∈ tree :=
      iff_of_false (fun hn => hx ⟨n,hn⟩) (mt (permanent_occurs x) hx)
    rw [weightedChange,ite_eq_left he,norm_zero]
    exact inv_nn _ _
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ))
    (f := weightedChange s) hS hl (Eventually.of_forall hu)

theorem support_convergence (cert : Grid.Certificate) :
    Tendsto (fun n => ∑' x, disagreement n x) atTop (𝓝 0) :=
  support_of_sum (entropy_summable cert)

end
end Collatz.Weights
