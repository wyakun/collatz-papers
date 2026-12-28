module

public import Histories.Rotation
public import Histories.Readout
public import Histories.CutoffCode
public import Histories.TailShares

/-! For a supplied cycle, the stopping test and the list of permanent
starts use only integer prices on its vertices. The proof that the
supplied set is a cycle is a separate input. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Squares.Distances

section

variable {n k j m a b x y z u r s t : ℕ}


def checkTurn (C : Finset ℕ) (n : ℕ) (q : ℕ → ℕ) : Bool :=
  decide (0 < n ∧ ∀ y ∈ C, y ≤ 2*n+1 ∧ certificate n q y = true)

def turnStarts (C : Finset ℕ) (k : ℕ) (p q : ℕ → ℕ) : Finset ℕ :=
  (C.filter (fun y => q y < 8*p y)).image (readStart k q)

open Classical

theorem checkTurn_iff (hx : x%2=1) (hp : x ∈ periodicPts U) (n : ℕ) :
    checkTurn (turn x) n (row n) = true ↔ Ready x n := by
  rw [checkTurn,decide_eq_true_eq,Ready]
  exact and_congr_right fun _ => forall_congr' fun y =>
    forall_congr' fun hy => and_congr_right fun _ => certificate_iff (turn_odd hx hp hy) _

theorem checkTurn_stops (hx : x%2=1) (hp : x ∈ periodicPts U) :
    ∀ᶠ n in atTop, checkTurn (turn x) n (row n) = true := by
  filter_upwards [eventually_ready hx hp] with n h using (checkTurn_iff hx hp n).mpr h

theorem turnStarts_exact (hx : x%2=1) (hp : x ∈ periodicPts U)
    (h : checkTurn (turn x) (k+1) (row (k+1)) = true) (z : ℕ) :
    z ∈ turnStarts (turn x) k (row k) (row (k+1)) ↔ Meets x z ∧ Permanent z := by
  have hr := (checkTurn_iff hx hp _).mp h
  rw [turnStarts,mem_image]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨hy',h₀⟩ := mem_filter.mp hy
    obtain ⟨hw,rfl⟩ := (decoded_iff (turn_odd hx hp hy')).mp ⟨h₀,he⟩
    obtain ⟨j,hj⟩ := (mem_turn hp).mp hy'
    exact ⟨⟨j,k+1,hj⟩,(turn_permanent hx hp hr hw hy').1⟩
  intro hw
  obtain ⟨hz,ht⟩ := (turn_labels hx hp hr z).mpr hw
  have hv := (mem_labels.mp hz).1
  exact ⟨_,mem_filter.mpr ⟨ht,(row_increase (odd_iter hv.1 _) k).mpr hv.pos⟩,readStart_eq hv rfl⟩

theorem finite_iff_cyclic (hx : x%2=1) :
    {z | Meets x z ∧ Permanent z}.Finite ↔ Cyclic x := by
  constructor
  · intro hf
    exact not_escape_iff.mp (fun he => escape_infinite hx he hf)
  rintro ⟨m,hp⟩
  obtain ⟨n,hn⟩ := (eventually_ready (odd_iter hx m) hp).exists
  apply (labels n).finite_toSet.subset
  rintro z ⟨hm,hz⟩
  exact ((turn_labels (odd_iter hx m) hp hn z).mpr
    ⟨(meets_iter m x).symm.trans hm,hz⟩).1

/-- The height condition already holds at depth one for the fixed
point. The strict comparison first succeeds at depth two. -/
theorem fixed_turn_example :
    checkTurn {1} 1 (row 1) = false ∧ checkTurn {1} 2 (row 2) = true ∧
    turnStarts {1} 1 (row 1) (row 2) = {1} := by
  decide +kernel

end
end Collatz.Histories
