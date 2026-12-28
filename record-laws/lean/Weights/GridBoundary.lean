module

public import Weights.Extremes
public import Weights.RoundTrip
public import Weights.ClockExample
public import Weights.PairedCuts

/-! The empty column and a strict comparison at exactly the cutoff.
The equality case is checked in the kernel at two different scales. -/

@[expose] public section

namespace Collatz.Weights.Grid

open Histories B2 Function Finset
open scoped Classical

noncomputable section

theorem omitted_column {u : ℕ} (hu : u < nUnits) : startRow u = 1152 ↔ u = nUnits-1 := by
  have h : startRow u ≤ 1151 ↔ residue u ≠ mod12-1 :=
    (start_iff u (show 1151 < 1152 by decide)).trans (active_last_iff (residue_mem hu).1)
  have hs := start_le u
  have he : residue (nUnits-1) = mod12-1 := by decide
  constructor
  · intro hu'
    have hr : residue u = mod12-1 := by by_contra e; have := h.mpr e; omega
    exact (slot_residue u).symm.trans
      ((congrArg slot (hr.trans he.symm)).trans (slot_residue _))
  · intro he'
    subst u
    have hg : ¬ startRow (nUnits-1) ≤ 1151 := fun ht => h.mp ht he
    omega

theorem cut23 : Clock.cut 1 13 23 1 = true := by decide +kernel

theorem value23 : table 13 23 = 1/2 := by
  have hle := Clock.cut_sound (by decide : 23%2=1) cut23
  have hh := entry_le (n:=12) (a:=1) (by decide) 23
  rw [entry,ite_eq_left (show legal 23 1 by unfold legal; decide),up,pow_one] at hh
  norm_num only at hle
  linarith only [hh, table_nn 12 (prev 23 1), hle]

theorem equality_boundary :
    Grid.threshold 61 2 = wall 256 * Grid.cutoff ∧
    ¬Grid.active 256 61 2 ∧ ¬Grid.active 256 61 3 ∧
    Grid.active 257 61 2 ∧ Grid.active 257 61 3 := by
  have he : pre 13 23 = 2^43 := by
    have hr := pre_exact (n:=13) le_rfl 23
    rw [value23] at hr
    have hc : (pre 13 23:ℝ) = 2^43 := hr.trans (by norm_num)
    exact_mod_cast hc
  have ht : Grid.threshold 61 2 = wall 256 * Grid.cutoff := by
    rw [Grid.threshold, show target 61 2 = 23 by decide, he]
    decide
  have h₀ : ¬ Grid.active 256 61 2 := not_lt.mpr ht.ge
  have h₁ : Grid.active 257 61 2 := ht.trans_lt (by decide)
  exact ⟨ht,h₀,fun h => h₀ ((active_pair 256 61 1).mp h),h₁,(active_pair 257 61 1).mpr h₁⟩

theorem equality_boundary29 : floorTable 29 13 23 = wall 256 * (2^29 / divAt 3) ∧
    ¬ keep 256 23 3 ∧ keep 257 23 3 := by
  have hr := depth_thirteen (n:=13) le_rfl 23
  rw [value23] at hr
  have hc : (floorTable 29 13 23:ℝ) = 2^28 := hr.trans (by norm_num)
  have h : floorTable 29 13 23 = 2^28 := by exact_mod_cast hc
  rw [keep_29 _ _ (by decide), keep_29 _ _ (by decide), h]
  decide

end
end Collatz.Weights.Grid
