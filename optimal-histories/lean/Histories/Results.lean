module

public import Histories.Initial
public import Histories.Missing
public import Histories.PhaseSum
public import Histories.Significand
public import Histories.Tests
public import Histories.Types
public import Histories.Witness
public import Histories.ExactBlocks

/-! Main statements in one place. All limits and equivalences refer to the actual odd dynamics or to the ordinary Collatz map. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

theorem least_iff_escape : Tendsto least atTop atTop ↔ CollatzConjecture := by
  refine ⟨fun h => ?_,least_escape⟩
  by_contra hf
  obtain ⟨N,_,he⟩ := freeze hf
  obtain ⟨k,hk,hle⟩ := ((eventually_ge_atTop N).and
    (h.eventually (eventually_gt_atTop (least N)))).exists
  exact hle.ne' (he k hk).1

theorem maximum_iff : Tendsto largest atTop (𝓝 1) ↔ CollatzConjecture := by
  refine ⟨fun h => ?_,largest_one⟩
  by_contra hf
  obtain ⟨N,hn,he⟩ := freeze hf
  obtain ⟨k,hk,hle⟩ := ((eventually_ge_atTop N).and
    (h.eventually (gt_mem_nhds (largest_bounds hn).1))).exists
  exact hle.ne (he k hk).2

theorem corrected_zero (K : ℝ) :
    Tendsto (corrected K) atTop (𝓝 0) ↔ CollatzConjecture :=
  ⟨fun h => excess_iff.mp (tendsto_nhds_unique (corrected_limit K) h),
    fun h => by rw [← excess_iff.mpr h]; exact corrected_limit K⟩

theorem arbitrarily_small {K : ℝ} (hK : 27 ≤ K) :
    (∀ ε : ℝ, 0 < ε → ∃ n > 0, corrected K n < ε) ↔ CollatzConjecture := by
  constructor
  · intro h
    apply excess_iff.mp
    apply le_antisymm _ excess_nonneg
    by_contra! hp
    obtain ⟨n,hn,hl⟩ := h excess hp
    exact hl.not_ge (excess_lt_corrected hK hn).le
  intro h ε hε
  exact ((eventually_gt_atTop 0).and (((corrected_zero K).mpr h).eventually
    (gt_mem_nhds hε))).exists

theorem split_criterion :
    CollatzConjecture ↔
      (∀ k, cycleFlag k (row k) (row (k+1)) = false) ∧
      Tendsto (fun n => restrictedBoard n (fun y => y ≠ 1 ∧ ¬Detected n y)) atTop (𝓝 0) := by
  have h₁ : (∀ k, cycleFlag k (row k) (row (k+1)) = false) ↔ ¬ExtraCycle := by
    simp [← finite_cycle_detection]
  have h₂ : Tendsto (fun n => restrictedBoard n (fun y => y ≠ 1 ∧ ¬Detected n y))
      atTop (𝓝 0) ↔ ¬ AnyEscape := by
    have he : escapeTotal ≤ 0 ↔ escapeTotal = 0 :=
      ⟨fun h => le_antisymm h (tsum_nonneg escapeTerm_nn),Eq.le⟩
    rw [← escapeTotal_pos,not_lt,he]
    exact ⟨tendsto_nhds_unique escape_separation,fun h => h ▸ escape_separation⟩
  rw [h₁,h₂,← not_or,← two_obstructions,not_not]

theorem component_recovery :
    Summable variation ∧
    Tendsto (fun n => ∑' x, |mass n x - atom x|) atTop (𝓝 0) ∧
    (∀ x, (∀ᶠ n in atTop, mass n x = atom x) ∧ (0 < atom x ↔ Permanent x)) ∧
    Tendsto (fun n => ∑' p, |observed n p - limitArray p|) atTop (𝓝 0) ∧
    (∀ x, x%2 = 1 →
      limitArray (tag x) = component x ∧ 0 < component x ∧
      (∀ m, U^[m] x ∈ periodicPts U →
        component x = dur (period x) (U^[m] x) * log 2 - period x * log 3) ∧
      (Escapes x → IsLUB (orbitEnergies x) (component x))) ∧
    (∀ p, (¬ ∃ x, x%2 = 1 ∧ tag x = p) → limitArray p = 0) ∧
    Tendsto board atTop (𝓝 (log (4/3) + cycleTotal + escapeTotal)) :=
  ⟨summable_variation,mass_l1,fun _ => ⟨stable_mass _,atom_positive⟩,recovery_l1,
    fun _ hx => ⟨array_at hx,component_pos hx,fun _ => cycle_recovery hx,escaping_lub hx⟩,
    fun _ => array_other,scalar_recovery⟩

theorem phase_minima (hx : x%2=1) (i : ℤ) :
    (closure (points x i)).IsWF ∧ (closure (future x i)).IsWF ∧
    (∀ d : ℕ, 0 < d →
      derivedSet^[d] (closure (points x i)) = futureUnits x (i+d) ∪ roof x ∧
      derivedSet^[d] (closure (future x i)) = futureUnits x (i+d) ∪ roof x) ∧
    (0 < share x i ↔ exactMin x i < floorAt x (i+1)) ∧
    (0 < share x i ↔ ∃! z, Permanent z ∧ Source x i z) ∧
    (∀ z, Permanent z → Source x i z → atom z = share x i) :=
  ⟨(well_order hx i).1,(well_order hx i).2,fun _ => derivatives hx i,share_pos hx i,
    phase_rule hx i,fun _ => phase_mass hx⟩

end
end Collatz.Histories
