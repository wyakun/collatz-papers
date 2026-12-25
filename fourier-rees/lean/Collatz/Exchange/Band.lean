module

public import Collatz.Exchange.Rows
public import Collatz.Opportunities.Single

/-!
# From single-frequency discounts to the positive sum
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Fourier GapLaw Precision Matching
open Opportunities (gap admissible)

theorem AllRows.bound {s n r h l : ℕ} {u v C γ A : ℝ} (hu : 0 < u)
    (hs : 0 < s) (hs' : 1 < s) (hn : u*s ≤ n)
    (hw : AllRows (gap u) γ A v C r s) (hk : Fits v s h l) :
    SumBound hs n h l v γ (C * loss A s) := by
  have ht := Nat.le_add_right s n
  change ∃ J, DisjointPairs (s+n) J ∧ positive hs ht J h l (cutoff v s) δ γ ≤ C * loss A s
  generalize hx : s+n = M at ht ⊢
  cases s with
  | zero => omega
  | succ s =>
    cases M with
    | zero => omega
    | succ m =>
      rw [Nat.cast_succ] at hn
      obtain ⟨p,hp,hgap,hmean⟩ := admissible hu (by omega : 0 < s) hn (by omega : s+n=m)
      have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
      have hn'' : 0 < n := by exact_mod_cast hn'
      have hrow : Row p m (s+1) := ⟨hp,hs',by omega,by rw [Nat.cast_succ,mul_comm,hmean]⟩
      exact ⟨_,disjoint (pieces m r), hw m p hrow (by linarith only [hgap]) hs ht h l hk⟩

/-- Uniformity includes arbitrarily long free words. The two input
inequalities concern one frequency in one independent segment. -/
theorem exchange (ext : Subspace.External.Schlickewei23)
    (dense : Compact) (sparse : Sparse) : Precision.Exchange := by
  intro u A γ hu hA hγ
  have hgu : 0 < gap u := by unfold gap; positivity
  obtain ⟨r,C,hC,hr⟩ := rows ext dense sparse hgu hγ hA
  refine ⟨width r,C,width_pos r,hC,?_⟩
  filter_upwards [hr,eventually_gt_atTop 1] with s hw hs'
  intro hs n hn h l hk
  exact hw.bound hu hs hs' hn hk

end

end Collatz.Exchange
