module

public import Histories.EndpointLimits
public import Histories.Conjecture

/-! On the basin of one the share at any given phase is exactly log(4/3). All other shares are at most log(10/9). -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

theorem fixed_share (hx : x%2=1) (h : ReachesOne U x) (i : ℤ) :
    share x i = log (4/3) := by
  obtain ⟨m,hm⟩ := h
  have ht : Meets x 1 := ⟨m,0,hm⟩
  have hr : Returns 1 0 1 := ⟨one_pos,U_one⟩
  have hs := cycle_series hx (hr.cyclic.transfer ht.symm) i
  rw [ht.period_eq,period_one,ht.component_eq,component_one] at hs
  simpa using hs

theorem small_share (hx : x%2=1) (h : ¬ ReachesOne U x) (i : ℤ) :
    share x i ≤ log (10/9) := by
  have he : toll 3 = log (10/9) := by norm_num [toll]
  rw [← he]
  by_cases hs : 0 < share x i
  · obtain ⟨z,hz,hp⟩ := share_winner hx hs
    have hne : z ≠ 1 := by
      rintro rfl
      exact h hp.meets.one
    have h₁ := hz.odd
    rw [← phase_mass hx hz hp]
    exact ((atom_le z one_pos).trans (score_le 1 z)).trans (toll_anti (by decide) (by omega))
  exact (not_lt.mp hs).trans (toll_nn 3)

theorem phase_threshold (hx : x%2=1) (i : ℤ) :
    log (10/9) < share x i ↔ ReachesOne U x := by
  constructor
  · exact fun h => by_contra fun he => h.not_ge (small_share hx he i)
  intro h
  rw [fixed_share hx h i]
  exact log_lt_log (by norm_num) (by norm_num)

theorem all_phases_iff (i : ℤ) :
    (∀ x, x%2=1 → log (10/9) < share x i) ↔ CollatzConjecture := by
  rw [conventional_iff,OddConjecture]
  exact forall_congr' fun _ => forall_congr' fun hx => phase_threshold hx i

end
end Collatz.Histories
