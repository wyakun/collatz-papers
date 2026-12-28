module

public import Histories.Extrema
public import Histories.Conjecture

/-! Two independent tests by consecutive finite layers. Each test is equivalent to the usual conjecture, without an assumption about which kind of counterexample could occur. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

def Rises := ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ least n < least (n+1)
def Drops := ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ largest (n+1) < largest n

lemma least_escape (hc : CollatzConjecture) : Tendsto least atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have h : ∀ᶠ n in atTop, ∀ x ∈ range M, 1 < x → ¬ Win n x := by
    apply (eventually_all_finset _).mpr
    intro x _
    by_cases hx : 1 < x
    · have hu : ¬ Permanent x := fun hp => hx.ne' (conjecture_iff_permanent.mp hc _ hp)
      filter_upwards [eventually_dead hu] with n hn using fun _ => hn
    exact Eventually.of_forall fun _ h' => (hx h').elim
  filter_upwards [h,eventually_gt_atTop 0] with n hn hp
  exact le_of_not_gt fun e => hn _ (mem_range.mpr e) (least_gt hp) (least_wins hp)

lemma peak_zero (hc : CollatzConjecture) : Tendsto peak atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    filter_upwards [eventually_gt_atTop 0] with n hn using hy.trans (peak_pos hn)
  intro y hy
  obtain ⟨M,hM⟩ := toll_small hy
  filter_upwards [eventually_gt_atTop 0,(least_escape hc).eventually (eventually_ge_atTop M)]
    with n hn he
  exact (peak_le hn).trans_lt (hM _ he)

lemma largest_one (hc : CollatzConjecture) : Tendsto largest atTop (𝓝 1) := by
  unfold largest
  simpa only [exp_zero] using (peak_zero hc).rexp

theorem freeze (hf : ¬ CollatzConjecture) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, least n = least N ∧ largest n = largest N := by
  obtain ⟨z,hz,hp⟩ := failure_iff.mp hf
  obtain ⟨M,hM⟩ := toll_small (atom_positive.mpr hp)
  have h : ∀ᶠ n in atTop, ∀ x ∈ range (M+z+1), score n x = atom x :=
    (eventually_all_finset _).mpr fun _ _ => stable_score _
  obtain ⟨N,hN,h₀⟩ := (h.and (eventually_gt_atTop 0)).exists
  have ha := least_actual hz (hp N h₀)
  have hb : peakLabel N < M := by
    by_contra! he
    have hu := (score_le N _).trans_lt (hM _ he)
    exact hu.not_ge ((atom_le z h₀).trans (peak_actual h₀ hz))
  have hm := hN (least N) (mem_range.mpr (by omega))
  have hq := hN (peakLabel N) (mem_range.mpr (by omega))
  have hperm : Permanent (least N) :=
    atom_positive.mp ((score_pos.mpr (least_wins h₀)).trans_eq hm)
  refine ⟨N,h₀,?_⟩
  intro n hn
  have hn' := h₀.trans_le hn
  refine ⟨le_antisymm (least_actual (least_gt h₀) (hperm n hn')) (least_mono h₀ hn),
    le_antisymm (largest_anti h₀ hn) (exp_le_exp.mpr ?_)⟩
  exact hq.trans_le ((atom_le _ hn').trans (peak_actual hn' (peak_gt h₀)))

lemma holds_rises (hc : CollatzConjecture) : Rises := by
  intro N
  by_contra! h
  have hh : ∀ n ≥ N+1, least n ≤ least (N+1) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact (h n (by omega) (by omega)).trans ih
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop (N+1)).and
    ((least_escape hc).eventually (eventually_gt_atTop (least (N+1))))).exists
  exact he.not_ge (hh n hn)

lemma holds_drops (hc : CollatzConjecture) : Drops := by
  intro N
  by_contra! h
  have hh : ∀ n ≥ N+1, largest (N+1) ≤ largest n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact ih.trans (h n (by omega) (by omega))
  have h₁ := (largest_bounds (Nat.succ_pos N)).1
  exact h₁.not_ge (ge_of_tendsto (largest_one hc)
    (by filter_upwards [eventually_ge_atTop (N+1)] with n hn using hh n hn))

theorem rises_iff : Rises ↔ CollatzConjecture := by
  refine ⟨fun h => ?_,holds_rises⟩
  by_contra hf
  obtain ⟨N,_,hh⟩ := freeze hf
  obtain ⟨n,hn,_,he⟩ := h N
  exact he.ne ((hh n hn).1.trans (hh (n+1) (by omega)).1.symm)

theorem drops_iff : Drops ↔ CollatzConjecture := by
  refine ⟨fun h => ?_,holds_drops⟩
  by_contra hf
  obtain ⟨N,_,hh⟩ := freeze hf
  obtain ⟨n,hn,_,he⟩ := h N
  exact he.ne ((hh (n+1) (by omega)).2.trans (hh n hn).2.symm)

theorem corrected_iff : Tendsto upper atTop (𝓝 0) ↔ CollatzConjecture :=
  ⟨fun h => excess_iff.mp (tendsto_nhds_unique upper_limit h),
    fun h => by rw [← excess_iff.mpr h]; exact upper_limit⟩

theorem board_iff : Tendsto board atTop (𝓝 (log (4/3))) ↔ CollatzConjecture := by
  rw [← excess_iff,excess,sub_eq_zero]
  exact ⟨tendsto_nhds_unique board_limit,fun h => h ▸ board_limit⟩

end
end Collatz.Histories
