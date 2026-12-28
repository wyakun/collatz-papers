module
public import Crossings.Geometry.Events
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Rational affine relations on rescaled crossing times have null
fibres in a single coordinate even if the clock is nonlinear. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open MeasureTheory Filter Function Set Geometry
open scoped Classical

private theorem null_equation {k : ℕ} {A : Set ℝ} {f : ℝ → ℝ}
    (ma : MeasurableSet A) (mf : Measurable f) (inj : InjOn f A)
    (b : ℝ) (c : Fin k → ℚ) (i : Fin k) (ci : c i ≠ 0) :
    ∀ᵐ v : Fin k → ℝ ∂volume, (∀ j, v j ∈ A) →
      b + ∑ j, (c j : ℝ)*f (v j) ≠ 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    let P := fun v : Fin (k+1) → ℝ => (∀ j, v j ∈ A) →
      b + ∑ j, (c j : ℝ)*f (v j) ≠ 0
    have meas : MeasurableSet {v | P v} := by
      have sum : Measurable (fun v : Fin (k+1) → ℝ =>
          b + ∑ j, (c j : ℝ)*f (v j)) :=
        measurable_const.add (Finset.measurable_sum _ fun j _ =>
          measurable_const.mul (mf.comp (measurable_pi_apply j)))
      rw [show {v | P v} = ({v : Fin (k+1) → ℝ | ∀ j, v j ∈ A} ∩
        {v | b + ∑ j, (c j : ℝ)*f (v j) = 0})ᶜ by ext; simp [P,imp_iff_not_or]]
      exact ((measurable_tuples ma _).inter (measurableSet_eq_fun sum measurable_const)).compl
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) i
    have he : MeasurePreserving e volume (volume.prod volume) :=
      measurePreserving_piFinSuccAbove (fun _ => (volume : Measure ℝ)) i
    let Q := fun p : ℝ × (Fin k → ℝ) => P (e.symm p)
    have mq : MeasurableSet {p | Q p} := meas.preimage e.symm.measurable
    have ae : ∀ᵐ p ∂volume.prod volume, Q p := by
      rw [Measure.ae_prod_iff_ae_ae mq]
      apply (Measure.ae_ae_comm (p := fun t v => Q (t,v)) mq).mpr
      apply Eventually.of_forall
      intro v
      rw [ae_iff]
      apply Set.Subsingleton.measure_zero
      have aux (t : ℝ) (h : ¬ Q (t,v)) :
          t ∈ A ∧ b + ((c i : ℝ)*f t +
            ∑ j, (c (i.succAbove j) : ℝ)*f (v j)) = 0 := by
        change ¬ ((∀ j, e.symm (t,v) j ∈ A) →
          b + ∑ j, (c j : ℝ)*f (e.symm (t,v) j) ≠ 0) at h
        obtain ⟨h1,h2⟩ := not_imp.mp h
        have h3 := not_not.mp h2
        rw [Fin.sum_univ_succAbove _ i] at h3
        simpa [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv] using
          And.intro (h1 i) h3
      intro x hx y hy
      obtain ⟨ax,ex⟩ := aux x hx
      obtain ⟨ay,ey⟩ := aux y hy
      exact inj ax ay (mul_left_cancel₀ (by exact_mod_cast ci : (c i : ℝ) ≠ 0)
        (add_right_cancel (add_left_cancel (ex.trans ey.symm))))
    exact (he.quasiMeasurePreserving.tendsto_ae.eventually ae).mono fun v h =>
      by simpa only [Q,e.symm_apply_apply] using h

/-- Independence of the weights, including one fixed nonzero weight. -/
theorem generic_weights {A : Set ℝ} {f : ℝ → ℝ} (ma : MeasurableSet A)
    (mf : Measurable f) (inj : InjOn f A) {b : ℝ} (hb : b ≠ 0) (k : ℕ) :
    ∀ᵐ v : Fin k → ℝ ∂volume, (∀ j, v j ∈ A) →
      LinearIndependent ℚ (fun i : Option (Fin k) => i.elim b (f ∘ v)) := by
  have aux : ∀ᵐ v : Fin k → ℝ ∂volume, ∀ c : Option (Fin k) → ℚ,
      (∀ j, v j ∈ A) →
      (∑ i, c i • i.elim b (f ∘ v)) = 0 → ∀ i, c i = 0 := by
    rw [ae_all_iff]
    intro c
    by_cases h : ∀ j, c (some j) = 0
    · refine Eventually.of_forall fun v _ e => ?_
      rw [Fintype.sum_option] at e
      have z : c none = 0 := by
        simpa [h,hb] using e
      rintro (_|i)
      · exact z
      · exact h i
    push Not at h
    obtain ⟨i,ci⟩ := h
    filter_upwards [null_equation ma mf inj ((c none : ℝ)*b)
      (fun j => c (some j)) i ci] with v hv
    intro m e
    rw [Fintype.sum_option] at e
    exact (hv m (by simpa [Rat.smul_def] using e)).elim
  filter_upwards [aux] with v hv
  exact fun m => Fintype.linearIndependent_iff.mpr fun c => hv c m

end Crossings.Sharp
