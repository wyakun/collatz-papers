module
public import Crossings.PrescriptionBridge.Data

/-! Equality of the two last-date conventions and the two small-path criteria. -/
@[expose] public section
noncomputable section
namespace Crossings.PrescriptionBridge
open Function Filter Set Geometry MeasureTheory
open scoped Topology

variable {x : ℕ → ℕ} {l m : ℕ} {F Z : Set ℝ} {U : Ultrafilter ℕ}

open Arithmetic
variable (W : Orbit U l x)

/-- Both definitions return zero on an empty sublevel set. -/
theorem date_eq (m : ℕ) (t : ℝ) : W.I (level l m t) = lastDate x l m t := by
  funext n
  let a := (1 + velocity l m * t) * duration l n
  change last (x n) (duration l n) (level l m t * (duration l n:ℝ)) = lastDate x l m t n
  rw [level,mul_right_comm]
  by_cases h : Finite.bitMin (x n) (duration l n) ≤ a
  · have g : IsGreatest (Below x l m t n) (Finite.hits (x n) (duration l n) a) :=
      Finite.hits_spec h
    have e : ∃ i, IsGreatest (Below x l m t n) i := ⟨_,g⟩
    rw [lastDate,dite_eq_left e]
    exact g.unique e.choose_spec
  · have ne : ¬ ∃ i, IsGreatest (Below x l m t n) i := by
      rintro ⟨i,gi⟩
      exact h ((Finite.bitMin_le _ gi.1.1).trans gi.1.2)
    have empty : ¬ ((Finset.range (duration l n+1)).filter
        (fun i => ht (x n) i ≤ a * Real.log 2)).Nonempty := by
      rintro ⟨i,hi⟩
      obtain ⟨le,b⟩ := Finset.mem_filter.mp hi
      rw [ht_eq_bits] at b
      exact h ((Finite.bitMin_le _ (Nat.le_of_lt_succ (Finset.mem_range.mp le))).trans
        ((mul_le_mul_iff_left₀ log_two_pos).mp b))
    rw [lastDate,dite_eq_right ne,last,dite_eq_right empty]

private theorem small_path {u : ℕ → ℚ} {h : ℝ}
    (e : Tendsto (fun n => ratHeight (along (x n) (u n) (W.I h n)) / duration l n)
      (U : Filter ℕ) (𝓝 0)) :
    ∃ a : W.scale.K, (W.S (W.I h) - W.X (W.I h) * a.val).val =
      -((W.N 0).val + seq U u) := by
  let y := fun n => along (x n) (u n) (W.I h n)
  have hy := (W.scale.mem_small y).mpr e
  refine ⟨⟨⟨_,W.scale.small_le hy⟩,hy⟩,?_⟩
  change (W.S (W.I h)).val - (W.X (W.I h)).val * seq U y = _
  rw [← W.X_val (W.at_I h),← W.S_val (W.at_I h),← W.N0]
  apply seq_eq.mpr
  refine Eventually.of_forall fun n => ?_
  change Finite.ps (x n) (W.I h n) - Finite.px (x n) (W.I h n) *
    along (x n) (u n) (W.I h n) = -((x n : ℚ) + u n)
  rw [Finite.along_eq,mul_add,mul_div_cancel₀ _ (Finite.px_ne _ _),Finite.ps]
  ring

/-- The rational observations have one common displacement at time zero.
The converse constructs the affine constant in the actual height field. -/
theorem shadow_iff (lp : 0 < l) (c d : ℝ) :
    W.Shadow c d ↔ ObservedShadow x U (W.I c) (W.I d) := by
  rw [shadow_iff_height lp W.cofinal]
  constructor
  · rintro ⟨z,a,b,ha,hb⟩
    let f := W.scale.realiz (W.N 0+z)
    have hf : seq U f = (W.N 0+z).val := W.scale.seq_realiz _
    exact ⟨fun n => -(f n),W.chart_value (z:=z) (h:=c) hf ⟨a,ha⟩,
      W.chart_value (z:=z) (h:=d) hf ⟨b,hb⟩⟩
  · rintro ⟨u,hc,hd⟩
    obtain ⟨a,ha⟩ := small_path W (h:=c) (u:=u) hc
    obtain ⟨b,hb⟩ := small_path W (h:=d) (u:=u) hd
    exact ⟨_,a,b,(sub_add_cancel _ _).symm,
      sub_eq_iff_eq_add.mp (Subtype.ext (hb.trans ha.symm))⟩

end Crossings.PrescriptionBridge
