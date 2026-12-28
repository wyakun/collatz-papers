module
public import Crossings.Parameters.Coordinates
public import Crossings.Gap.Local
public import Crossings.Geometry.Events

/-! Measurable base-field classes and small displacements on each algebraic class. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Parameters Real

open scoped Topology
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)


theorem B_equiv : Equivalence W.BClass where
  refl a := by rw [BClass,sub_self]; exact W.scale.B.zero_mem
  symm := by
    intro a b h
    simpa only [BClass,neg_sub] using W.scale.B.neg_mem h
  trans := by
    intro a b c h k
    simpa only [BClass,sub_add_sub_cancel] using W.scale.B.add_mem k h

theorem alg_of_base {t u : ℝ} (h : W.BClass t u) : W.algClass t u :=
  isAlgebraic_algebraMap (A := W.scale.L) (⟨_,h⟩ : W.scale.B)

theorem alg_meas (input : Schlickewei) (t : ℝ) :
    MeasurableSet (timeClass W.T W.algClass t) := by
  let c : ℝ → Fin 1 → ℝ := fun u _ => u
  have hc : Continuous c := continuous_pi fun _ => continuous_id
  have f := (W.shifted_controlled (W.vertical t)).fsigma W.cofinal
    (wide_tame W.scale) (b := ∅) countable_empty 1
  rw [enlarge_empty] at f
  convert f.measurable.preimage hc.measurable using 1
  ext u
  change u ∈ Icc 0 W.T ∧ W.algClass t u ↔
    (∀ _ : Fin 1, u ∈ Icc 0 W.T) ∧ ¬AlgebraicIndependent (wideC W.scale)
      ((fun y => W.vertical y - W.vertical t) ∘ c u)
  have eq : ((fun y => W.vertical y - W.vertical t) ∘ c u) =
      ![W.vertical u - W.vertical t] := by funext i; fin_cases i; rfl
  rw [eq,algebraicIndependent_iff_transcendental,W.algClass_iff input]
  simp [Transcendental]

abbrev Fiber (t : ℝ) := ↥(timeClass W.T W.algClass t)
variable {t : ℝ}

def diff (a : W.Fiber t) := W.S (W.date t) - W.S (W.date a.val)
def slopeUnit (a : W.Fiber t) : W.scale.Lˣ := Units.mk0 (W.X (W.date a.val)) (W.X_ne _)

theorem diff_alg (a : W.Fiber t) : IsAlgebraic W.scale.B (W.diff a) := by
  rw [diff,← neg_sub]
  exact IsAlgebraic.neg a.property.2

theorem slopeUnit_mem (a : W.Fiber t) : W.slopeUnit a ∈ W.scale.G :=
  ⟨corePrimes,W.X_pure _⟩

theorem diff_D (a b : W.Fiber t) :
    (W.diff a - W.diff b) / (W.slopeUnit a : W.scale.L) =
      W.D (W.date a.val) (W.date b.val) := by
  rw [diff,diff,sub_sub_sub_cancel_left]
  rfl

theorem diff_int (a : W.Fiber t) :
    ∀ᶠ b in 𝓝 a, (W.diff a - W.diff b) / (W.slopeUnit a : W.scale.L) ∈ W.scale.O :=
  Eventually.of_forall fun b => by rw [W.diff_D]; exact W.D_int _ _

theorem diff_height (a : W.Fiber t) :
    Tendsto (fun b : W.Fiber t => W.scale.h ((W.diff a - W.diff b) /
      (W.slopeUnit a : W.scale.L))) (𝓝 a) (𝓝 0) := by
  have l : Tendsto (fun b : W.Fiber t => b.val) (𝓝 a) (𝓝 a.val) :=
    continuous_subtype_val.tendsto a
  have g := (l.sub (tendsto_const_nhds (x := a.val))).abs.const_mul (log 4)
  rw [sub_self,abs_zero,mul_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun b => W.scale.h_nonneg _) fun b => ?_
  rw [W.diff_D]
  exact W.D_height (W.at_date a.val) (W.at_date b.val)
    (W.date_lim a.property.1) (W.date_lim b.property.1)

theorem diff_w (a : W.Fiber t) (v : Place) :
    Tendsto (fun b : W.Fiber t => W.scale.w v ((W.diff a - W.diff b) /
      (W.slopeUnit a : W.scale.L))) (𝓝 a) (𝓝 0) := by
  have g := (W.diff_height a).neg
  rw [neg_zero] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le g (W.diff_height a)
    (fun b => (abs_le.mp (W.scale.abs_w_le v _)).1)
    (fun b => (abs_le.mp (W.scale.abs_w_le v _)).2)

theorem diff_e (a : W.Fiber t) :
    Tendsto (fun b : W.Fiber t => W.scale.e (((W.diff a - W.diff b) /
      (W.slopeUnit a : W.scale.L))⁻¹)) (𝓝 a) (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (W.diff_height a)
    (fun b => W.scale.e_nonneg _) (fun b => (W.scale.e_le _).trans_eq (W.scale.h_inv _))

theorem time_classes (input : Schlickewei) : TimeClasses W.T W.BClass := by
  refine ⟨W.B_equiv,?_⟩
  intro t ht
  let a : W.Fiber t := ⟨t,ht,W.alg_of_base (W.B_equiv.refl t)⟩
  have c := (W.scale.data input).closed_fiber W.diff W.slopeUnit W.diff_alg
    W.slopeUnit_mem W.diff_int W.diff_w a
  obtain ⟨D,hD,e⟩ := isClosed_induced_iff.mp c
  have eq (b : W.Fiber t) : b.val ∈ D ↔ W.BClass t b.val := by
    have k := Set.ext_iff.mp e b
    change b.val ∈ D ↔ W.diff b - W.diff a ∈ W.scale.B at k
    rw [diff,diff,sub_sub_sub_cancel_left] at k
    exact k.trans ⟨W.B_equiv.symm,W.B_equiv.symm⟩
  have ee : timeClass W.T W.BClass t = timeClass W.T W.algClass t ∩ D := by
    ext y
    constructor
    · rintro ⟨hy,h⟩
      have m : y ∈ timeClass W.T W.algClass t := ⟨hy,W.alg_of_base h⟩
      exact ⟨m,(eq ⟨_,m⟩).mpr h⟩
    · rintro ⟨hy,h⟩
      exact ⟨hy.1,(eq ⟨_,hy⟩).mp h⟩
  rw [ee]
  exact (W.alg_meas input t).inter hD.measurableSet

end Crossings.Geometry.Window
