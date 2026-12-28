module
public import Crossings.Applications.Dependence
public import Crossings.Parameters.Lists
public import Crossings.Orbit.Packing
public import Crossings.Geometry.Project

/-! Last crossings and one-time samples with the two stated external inputs. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Parameters Real MeasureTheory

open scoped Topology
variable {U : Ultrafilter ℕ}

variable {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)


variable (st : Schlickewei) (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)

include st np

/-- Lemma 4.2, including the relative closedness of every piece. -/
theorem time_class_lemma (b : Set (A U)) (hb : b.Countable) :
    (∃ D : Set ℝ, D.Countable ∧ D ⊆ Icc 0 W.T ∧
      ∀ t ∈ Icc 0 W.T, IsAlgebraic (W.stateField b) (W.vertical t) →
        ∃ u ∈ D, W.algClass u t) ∧
    ∀ t, MeasurableSet (timeClass W.T W.algClass t) ∧
      (timeClass W.T W.BClass '' timeClass W.T W.algClass t).Countable ∧
      ∀ u : W.Fiber t, IsClosed {a : W.Fiber t | W.BClass u.val a.val} := by
  refine ⟨(W.vertical_tight st).exceptional (wide_tame W.scale) hb,
    fun t => ⟨W.alg_meas st t,W.split_classes st np t,?_⟩⟩
  intro u
  have c := (W.scale.data st).closed_fiber W.diff W.slopeUnit W.diff_alg
    W.slopeUnit_mem W.diff_int W.diff_w u
  convert c using 1
  ext a
  change W.BClass u.val a.val ↔ W.diff a - W.diff u ∈ W.scale.B
  rw [diff,diff,sub_sub_sub_cancel_left]
  exact ⟨W.B_equiv.symm,W.B_equiv.symm⟩

/-- Theorem 4.1. The event quantifies over all dates realizing the
given normalized times, using the two coefficient fields in the paper. -/
theorem last_crossings_result (b : Set (A U)) (hb : b.Countable) :
    W.LastCrossings W.Shadow (W.Both b) :=
  (W.crossing_event st (W.event_data st np hb) (W.event_dependent b)).project
    (fun _ _ => W.both) (W.both_dependent b)

/-- Maximality even for the weaker event that one of the two independence
properties holds at some representatives. -/
theorem last_either (b : Set (A U)) (hb : b.Countable) :
    W.LastCrossings W.Shadow (W.EitherAtSome b) :=
  (W.last_crossings_result st np b hb).project (fun _ _ => W.either_of_both) (W.either_dependent b)

/-- Corollary 4.4. The same time set works for every fixed parameter list. -/
theorem time_result (V : Window U (Finite.size J) J x) {ε : ℝ} (he : 0 < ε)
    (endpoints : ∀ᶠ n in (U : Filter ℕ), Finite.endpointHyp ε (x n) (J n))
    (b : Set (A U)) (hb : b.Countable) :
    V.TimeCrossings V.BClass (V.Both b) ε :=
  (V.time_event st (V.time_classes st) (V.event_data st np hb) he endpoints).project
    (fun _ _ => V.both)

/-- The concrete supply of samples for a single window and a bounded
number of varying parameters. -/
theorem limitLaw (V : Window U (Finite.size J) J x) :
    Finite.LimitLaw V V.Shadow V.BClass where
  classes := V.time_classes st
  budget := V.budget st
  link := V.link
  common := V.common
  light := V.light st
  event := by
    intro k s _ C B β hb _ l
    exact V.samples st np k C hb l

theorem lawful : Finite.Lawful :=
  fun V => ⟨_,_,V.limitLaw st np⟩

theorem pointLaw : Finite.PointLaw := by
  intro U H J x V
  exact ⟨_,V.budget st,fun C _ _ _ => V.one_position st np C⟩

theorem boundedLaw {m : ℕ} {C : ℝ} (hm : 1 < m) (odd : Odd m) :
    Finite.DiscountLaw (Finite.boundedHyp m C) :=
  Finite.discount_bounded (fun V => ⟨V.limitLaw st np,V.exchange st⟩) hm odd

theorem shiftedLaw {m r : ℕ} {C ρ : ℝ} {P : Finset Pr}
    (hm : 1 < m) (odd : Odd m) (hr : 0 < ρ) :
    Finite.DiscountLaw (Finite.shiftHyp m ρ P C r) :=
  Finite.discount_shift (fun V => ⟨V.limitLaw st np,V.exchange st⟩) hm odd hr

end Crossings.Geometry.Window
