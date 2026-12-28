module
public import Crossings.Sharp.Generic
public import Crossings.Sharp.Affine
public import Crossings.Sharp.State
public import Crossings.Sharp.PairPass

/-! Passing all lists of at most three terms on typical level tuples.
The auxiliary prime is fixed before taking any limits. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Geometry Geometry.Window Arithmetic Filter MeasureTheory Parameters
open Crossings.Finite Set Function
open scoped Classical Topology

variable {U : Ultrafilter ℕ} {p : Pr} {k : ℕ}
  (W : Window U (size spanN) spanN (start p.val))

/-- The two weight families are used separately. The intercept has
one fixed weight, and each new slope contributes one additional weight. -/
def Typical (v : Fin k → ℝ) : Prop :=
  LinearIndependent ℚ (fun i => Real.log 2 - W.q (v i) * Real.log 2) ∧
  LinearIndependent ℚ (fun i : Option (Fin k) =>
    i.elim (Real.log 2 / 2) (fun j => W.q (v j) * Real.log 2))

theorem typical_ae (hp : 5 ≤ p.val) (k : ℕ) :
    ∀ᵐ v : Fin k → ℝ ∂volume, (∀ j, v j ∈ Ioo (left p.val) (right p.val)) →
      Typical W v := by
  let f := fun t => W.q t * Real.log 2
  have mf : Measurable f := W.q_measurable.mul_const _
  have inj : InjOn f (Ioo (left p.val) (right p.val)) := by
    intro a ha b hb e
    exact W.q_strict.injOn (open_band W hp ha) (open_band W hp hb)
      (mul_right_cancel₀ log_two_pos.ne' e)
  have neg : InjOn (fun t => Real.log 2 - f t) (Ioo (left p.val) (right p.val)) := by
    intro a ha b hb e
    exact inj ha hb (sub_right_injective e)
  have nz : Real.log 2 / 2 ≠ 0 := (half_pos log_two_pos).ne'
  filter_upwards [generic_weights measurableSet_Ioo mf inj nz k,
    generic_weights measurableSet_Ioo (measurable_const.sub mf) neg nz k] with v a b
  exact fun m => ⟨(linearIndependent_option.mp (b m)).1,a m⟩

theorem Typical.injective {v : Fin k → ℝ} (hv : Typical W v) : Injective (W.q ∘ v) := by
  intro i j e
  exact hv.1.injective (by dsimp [comp] at e ⊢; rw [e])

theorem typical_pass (input : External.Schlickewei) (hp : 5 ≤ p.val)
    (C : Format) (hM : C.M ≤ 3) (cpr : corePrimes ⊆ C.P) (out : p ∉ C.P)
    {β : ℕ → ℝ} (tb : Tendsto β (U : Filter ℕ) (𝓝 0)) {v : Fin k → ℝ}
    (hv : Typical W v) (mem : ∀ i, v i ∈ Ioo (left p.val) (right p.val))
    (j : ℕ → Fin k → ℕ) (bd : ∀ᶠ n in (U : Filter ℕ), ∀ i, j n i ≤ spanN n)
    (lm : ∀ i, Lim U (size spanN) (fun n => j n i) (W.q (v i))) :
    ∀ᶠ n in (U : Filter ℕ), Injective (j n) ∧
      Pass C ∅ (Finite.cap spanN β n) (shortcut (start p.val n) ∘ j n) := by
  let date := fun i n => j n i
  let Y := fun n => shortcut (start p.val n) ∘ j n
  let V := fun i => moving W p (date i)
  let X := fun i => W.X (date i)
  have few : W.scale.Rate (Finite.cap spanN β) 0 := cap_lim W tb
  have h (i) : Within U spanN (date i) := bd.mono fun _ e => e i
  choose r hr hn hs using fun i => phase W hp (h i) (lm i) (crossing_late W hp (mem i))
  have p2 : p ≠ two := fun e => out (e.symm ▸ cpr (by simp [corePrimes] : two ∈ corePrimes))
  have p3 : p ≠ three := fun e => out (e.symm ▸ cpr (by simp [corePrimes] : three ∈ corePrimes))
  have wi : LinearIndependent ℚ (fun i => W.scale.w v2 (V i)) := by
    simpa only [V,moving_two W p2 (h _) (lm _)] using hv.1
  have ai : AlgebraicIndependent W.scale.K (fun i : Option (Fin k) =>
      i.elim (intercept W) X) := by
    refine ai_of_weight _ _ ?_ ?_
    · rintro (_|i)
      · exact intercept_ne W hp
      · exact W.X_ne _
    · have eq : (fun i : Option (Fin k) => W.scale.w v2 (i.elim (intercept W) X)) =
          (fun i : Option (Fin k) => i.elim (Real.log 2 / 2)
            (fun j => W.q (v j) * Real.log 2)) := by
        funext i
        cases i with
        | none => exact intercept_two W hp
        | some i => exact W.X_two (h i) (lm i)
      rw [eq]
      exact hv.2
  refine Eventually.and (injective_lim (hv.injective W) lm) (Eventually.and ?_ ?_)
  · refine state_pass input W.scale (Y:=fun n => states (Y n)) hM out few V r hr
      (fun i => moving_pure W cpr p (date i))
      (fun i => moving_prime W p2 p3 (h i)) wi ?_
    intro i
    unfold V
    rw [← hn i,← W.N_val (h i),inc_seq]
    simp only [Y,states,comp_apply,shortcut,date,Rat.cast_natCast]
    rfl
  · refine pair_pass W.scale (Y:=fun n => pairs (Y n)) hM few (intercept W) X r hr ai ?_
    rintro (i|i)
    · change _ = inc U (intercept W + (r i).val * W.X (date i)).val
      rw [← hs i,← W.S_val (h i),inc_seq]
      rfl
    · change _ = inc U (W.X (date i)).val
      rw [← W.X_val (h i),inc_seq]
      rfl

end Crossings.Sharp
