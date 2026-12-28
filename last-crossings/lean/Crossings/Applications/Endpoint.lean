module
public import Crossings.Applications.Windows

/-! The endpoint threshold for dates in Theorem 1.1 and Corollary 4.4.
When the minimum is zero in the limit, retain the factor γ − 1 from
the bound on the slope. A positive minimum needs only the initial cap. -/
@[expose] public section
noncomputable section
namespace Crossings
open Filter Set MeasureTheory External Arithmetic Parameters Geometry
open scoped Topology

variable {U : Ultrafilter ℕ} {J x : ℕ → ℕ}

namespace Geometry.Window

theorem endpoint_mass (W : Window U (Finite.size J) J x) {Q : ℝ → ℝ → Prop}
    (budget : Budget W.p W.T Q W.p) (classes : TimeClasses W.T Q) {ε : ℝ}
    (ends : ∀ᶠ n in (U : Filter ℕ),
      bits (x n) ≤ (1-ε)*J n ∧ (gamma-1)*ε*J n ≤ bits (step^[J n] (x n))) :
    ε/gamma ≤ volume.real (times W.T Q) := by
  rw [div_le_iff₀ (zero_lt_one.trans gamma_range.1)]
  apply le_of_mul_le_mul_right _ log_two_pos
  rw [mul_assoc,gamma_log_two]
  rcases W.h₀_nonneg.eq_or_lt with zero|pos
  · have terminal : (gamma-1)*ε*Real.log 2 ≤ W.θ := by
      apply ge_of_tendsto (Finite.bit_end_lim W)
      filter_upwards [ends,W.grow_pos] with n hn ng
      rw [le_div_iff₀ ng,mul_right_comm]
      exact mul_le_mul_of_nonneg_right hn.2 log_two_pos.le
    apply le_of_mul_le_mul_left _ (sub_pos.mpr gamma_range.1)
    linarith [W.times_zero_min budget classes zero.symm]
  · have init : W.p₀ ≤ (1-ε)*Real.log 2 := by
      apply le_of_tendsto (Finite.bit_start_lim W)
      filter_upwards [ends,W.grow_pos] with n hn ng
      rw [div_le_iff₀ ng,mul_right_comm]
      exact mul_le_mul_of_nonneg_right hn.1 log_two_pos.le
    have v := W.times_bound budget classes (le_refl 0) W.T_nonneg le_rfl pos
    rw [W.p_zero,sub_zero,Finite.full_time W] at v
    rw [Finite.full_time W]
    linarith

variable (st : Schlickewei)
    (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)
include st np

/-- Corollary 4.4 with the reduced terminal height. -/
theorem independent_times_endpoint
    (long : Tendsto J (U : Filter ℕ) atTop) (pos : ∀ᶠ n in (U : Filter ℕ), 0 < x n)
    {ε : ℝ} (he : 0 < ε)
    (ends : ∀ᶠ n in (U : Filter ℕ),
      bits (x n) ≤ (1-ε)*J n ∧ (gamma-1)*ε*J n ≤ bits (step^[J n] (x n))) :
    ∃ V : Window U (Finite.size J) J x, ∀ b : Set (A U), b.Countable →
      V.TimeCrossings V.BClass (V.Both b) ε := by
  have co : (U : Filter ℕ) ≤ atTop :=
    (show Scale U from ⟨Finite.size J,tendsto_natCast_atTop_atTop.comp long⟩).cofinal
  obtain ⟨V⟩ := Finite.window_exists co long pos (L:=1-ε) (ends.mono fun _ h => h.1)
  have cl := V.time_classes st
  have bound := V.endpoint_mass (V.budget st) cl ends
  refine ⟨V,?_⟩
  intro b hb
  have ev := V.event_data st np hb
  have e : V.TimeCrossings V.BClass (V.event b) ε := {
    inside := by simpa only [Finite.full_time V] using times_subset V.T V.BClass
    measurable := cl.times_measurable
    size := bound
    leb := time_sample ev cl
    cantor := time_cantor ev cl ((div_pos he (zero_lt_one.trans gamma_range.1)).trans_le bound) }
  exact e.project (fun _ _ => V.both)

end Geometry.Window

namespace Finite

/-- Theorem 1.1 with one tolerance and threshold for both parts. -/
theorem finite_trajectories_endpoint (st : Schlickewei)
    (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)
    {k : ℕ} {τ : ℝ} (hk : 0 < k) (C : Format) (s : ℕ) (ε : ℝ) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℕ, 0 < x →
      ∀ B : Finset ℂ, B.card ≤ s →
        (∀ a b : ℝ, Band x N a b →
          (max (b/gamma-a-τ*N) 0)^k ≤ (levelCount k C B x N a b β : ℝ)) ∧
        (bits x ≤ (1-ε)*N → (gamma-1)*ε*N ≤ bits (step^[N] x) →
          (max (ε/gamma-τ) 0)^k * (N:ℝ)^k ≤ (dateCount k C B x N β : ℝ)) := by
  let F : DateHyp := fun y n => bits y ≤ (1-ε)*n ∧ (gamma-1)*ε*n ≤ bits (step^[n] y)
  have lim : DateLimit k C s (ε/gamma) F := by
    intro U N y W β B hB hp t h
    have law := W.limitLaw st np
    exact law.dateMass hk hB hp t (W.endpoint_mass law.budget law.classes h)
  have lev : LevelLimit k C s false gamma unconditioned :=
    Lawful.levels (Window.lawful st np) hk C s
  obtain ⟨β,p,N₀,l,d⟩ := common_tolerance (F:=unconditioned) (fun _ h => h)
    (uniform_level (o:=false) hk gamma_range.1.le ht (L:=2) (fun band _ pos => band.bounded pos) lev)
    (uniform_date hk ht (L:=1-ε) (fun h => h.1) lim)
  exact ⟨β,p,N₀,fun N hn y hy B hb => ⟨fun a b h => l N hn y hy a b h trivial B hb,
    fun h e => d N hn y hy ⟨h,e⟩ B hb⟩⟩

end Finite
end Crossings
