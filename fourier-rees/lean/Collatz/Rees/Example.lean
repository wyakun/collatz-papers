module

public import Collatz.Rees.Projection

/-!
# A word with a common carry of two

The waiting times are 2, 2, 1. The small residues are identified
by uniqueness and checked by kernel reduction. The orbit statement
also follows from the general realization theorem.
-/

@[expose] public section

namespace Collatz.Rees

open Function

def sample : Schedule :=
  Schedule.ofGaps (fun i => if i < 2 then 2 else 1) (by intro i; split <;> decide)

theorem sample_values :
    sample.E 3 = 5 ∧ sample.B 3 = 37 ∧ sample.Z 3 = 65 ∧ sample.W 3 = 56 ∧
    sample.n 3 = 1 ∧ sample.u 3 = 2 ∧ sample.carry 3 = 2 ∧
    sample.initial 3 = 33 ∧ sample.final 3 = 29 := by
  have h1 : z 1 5 = 21 := (z_unique (i := 1) (L := 5) (a := 21) (by decide) (by decide) (by decide)).symm
  have h2 : z 2 3 = 7 := (z_unique (i := 2) (L := 3) (a := 7) (by decide) (by decide) (by decide)).symm
  have h3 : z 3 1 = 1 := (z_unique (i := 3) (L := 1) (a := 1) (by decide) (by decide) (by decide)).symm
  have hw : sample.Z 3 = 65 := by
    rw [Schedule.Z,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    have e0 : sample.zTerm 3 0 = N 0 * z 1 5 := rfl
    have e1 : sample.zTerm 3 1 = N 2 * z 2 3 := rfl
    have e2 : sample.zTerm 3 2 = N 4 * z 3 1 := rfl
    rw [e0,e1,e2,h1,h2,h3]
    decide
  have he : sample.E 3 = 5 := by decide
  have hb : sample.B 3 = 37 := by decide
  have hv : sample.W 3 = 56 := by
    have h := sample.raw_pair 3
    rw [he,hw,hb] at h
    norm_num [N,M] at h
    omega
  rw [Schedule.initial,Schedule.final,Schedule.carry,Schedule.n,Schedule.u,he,hb,hw,hv]
  decide

theorem sample_orbit : U 33 = 25 ∧ U 25 = 19 ∧ U 19 = 29 ∧ U^[3] 33 = 29 := by
  have h := Schedule.actual_pair (F := sample) (s := 3) (by decide) (by decide)
  obtain ⟨_,_,_,_,_,_,_,he,hf⟩ := sample_values
  refine ⟨?_,?_,?_,he ▸ hf ▸ h.2.2⟩
  · exact (Squares.Distances.step_values (a := 2) (by decide) (by decide)).1
  · exact (Squares.Distances.step_values (a := 2) (by decide) (by decide)).1
  exact (Squares.Distances.step_values (a := 1) (by decide) (by decide)).1

end Collatz.Rees
