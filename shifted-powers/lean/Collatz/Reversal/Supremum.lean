module

public import Collatz.Reversal.Probability

/-!
# The infinite strict avoidance probability as a decreasing limit
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

def psi (q u : ℝ) := ⨅ n, avoid q u n

variable {q u : ℝ}

lemma avoid_bdd (hq : Bias q) (u : ℝ) : BddBelow (Set.range (avoid q u)) :=
  ⟨0,by rintro _ ⟨n,rfl⟩; exact (avoid_bounds hq _ _).1⟩

theorem psi_limit (hq : Bias q) (u : ℝ) :
    Tendsto (avoid q u) atTop (𝓝 (psi q u)) :=
  tendsto_atTop_ciInf (avoid_mono hq _) (avoid_bdd hq _)

theorem psi_bounds (hq : Bias q) (u : ℝ) : 0 ≤ psi q u ∧ psi q u ≤ 1 := by
  have h := psi_limit hq u
  exact ⟨ge_of_tendsto h (Eventually.of_forall fun _ => (avoid_bounds hq _ _).1),
    le_of_tendsto h (Eventually.of_forall fun _ => (avoid_bounds hq _ _).2)⟩

lemma psi_closed (hq : Bias q) (hu : u ≤ 0) : psi q u = 0 :=
  le_antisymm ((ciInf_le (avoid_bdd hq u) 0).trans_eq (avoid_closed _ hu _))
    (psi_bounds hq _).1

theorem psi_step (hq : Bias q) (hu : 0 < u) :
    psi q u = q*psi q (u+slope-1) + (1-q)*psi q (u+slope) := by
  have hl := (psi_limit hq u).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hl
  have hr := ((psi_limit hq (u+slope-1)).const_mul q).add
    ((psi_limit hq (u+slope)).const_mul (1-q))
  exact hr.congr' (Eventually.of_forall fun n => (avoid_step _ hu n).symm)

lemma psi_mono (hq : Bias q) : Monotone (psi q) := by
  intro u v hu
  apply le_of_tendsto_of_tendsto' (psi_limit hq u) (psi_limit hq v)
  intro n
  exact prob_mono hq (fun _ h i hi => (h i hi).trans_le hu)

end

end Collatz.Reversal
