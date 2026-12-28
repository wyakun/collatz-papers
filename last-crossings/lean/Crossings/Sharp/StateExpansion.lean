module
public import Crossings.Sharp.StateProjection

/-! Separate the constant part of each translated monomial. Treating
the variable occurrences one at a time permits arbitrary fixed degree
and repeated occurrences of the same variable. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Filter Arithmetic External Submodule
open scoped Classical

variable {U : Ultrafilter ℕ} (s : Scale U) {P : Finset Pr} {p : Pr}
  {ι J : Type*} {V : ι → s.L} (r : ι → s.K)

theorem phase_mem (v : J → Option ι) (t : Finset J) :
    (∏ j ∈ t, (v j).elim 1 (fun i => (r i).val.val)) ∈ s.small := by
  apply s.small.prod_mem
  intro j _
  cases v j with
  | none => exact s.small.one_mem
  | some i => exact (r i).property

theorem phase_ne (hr : ∀ i, r i ≠ 0) (v : J → Option ι) (t : Finset J) :
    (∏ j ∈ t, (v j).elim 1 (fun i => (r i).val.val)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  cases v j with
  | none => exact one_ne_zero
  | some i => exact fun h => hr i (Subtype.ext (Subtype.ext h))

/-- The factor b accumulates the positive-degree choices made so far.
The pure factor a may have arbitrarily high height. -/
theorem translated_remainder (hp : p ∉ P)
    (hV : ∀ i, Pure (insert p P) (V i).val) (hw : ∀ i, 0 < s.w (some p) (V i))
    {a : Q U} (ha : Pure P a) (v : J → Option ι) (t : Finset J)
    (b : s.L) (hb : Pure (insert p P) b.val) (bw : 0 ≤ s.w (some p) b) :
    a * b.val * (∏ j ∈ t, (v j).elim 1 (fun i => (V i + (r i).val).val)) -
    a * b.val * (∏ j ∈ t, (v j).elim 1 (fun i => (r i).val.val)) ∈
      offClass s (insert p P) := by
  induction t using Finset.induction_on generalizing b with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj]
    cases v j with
    | none => simpa only [Option.elim,one_mul] using ih b hb bw
    | some i =>
      have pure : Pure (insert p P) (b * V i).val := hb.mul (hV i)
      have pos : 0 < s.w (some p) (b * V i) := by
        rw [s.w_mul _ (fun e => hb.nz (congrArg Subtype.val e))
          (fun e => (hV i).nz (congrArg Subtype.val e))]
        exact add_pos_of_nonneg_of_pos bw (hw i)
      have h₁ := ih (b * V i) pure pos.le
      have h₂ := offClass_mul s (phase_mem s r v t) (positive_offClass s hp ha pure pos)
      rw [mul_comm] at h₂
      have h₃ := (offClass s (insert p P)).add_mem h₁ h₂
      rw [sub_add_cancel] at h₃
      have h₄ := offClass_mul s (show (r i).val.val ∈ s.small from (r i).property)
        (ih b hb bw)
      simp only [Option.elim,Subfield.coe_add,Subfield.coe_mul] at h₃ h₄ ⊢
      convert (offClass s (insert p P)).add_mem h₃ h₄ using 1
      ring

variable {M d : ℕ} {c : Fin M → s.K} {z : Fin M → Q U}
  {v : Fin M → Fin d → Option ι}

/-- Every nonzero coefficient needs another nonzero coefficient with
prime multiplier in its own small class. -/
theorem state_partner (input : Schlickewei) (hp : p ∉ P)
    (hr : ∀ i, r i ≠ 0) (hV : ∀ i, Pure (insert p P) (V i).val)
    (hw : ∀ i, 0 < s.w (some p) (V i)) (hz : ∀ i, Pure P (z i))
    (ev : ∑ i, (c i).val.val * z i *
      (∏ j, (v i j).elim 1 (fun t => (V t + (r t).val).val)) = 0)
    (i : Fin M) (hi : c i ≠ 0) :
    ∃ j, j ≠ i ∧ c j ≠ 0 ∧ z j / z i ∈ s.small := by
  let D := offClass s (insert p P)
  let f (l : Fin M) := (c l).val.val * (z l / z i) *
    (∏ j, (v l j).elim 1 (fun t => (r t).val.val))
  have total : ∑ l, f l ∈ D := by
    have h : ∑ l, ((c l).val.val * z l *
        (∏ j, (v l j).elim 1 (fun t => (V t + (r t).val).val)) / z i - f l) ∈ D := by
      apply D.sum_mem
      intro l _
      have u := translated_remainder s r hp hV hw ((hz l).div (hz i)) (v l)
        Finset.univ 1 (pure_one _ _) (s.w_one _).ge
      have g := offClass_mul s (show (c l).val.val ∈ s.small from (c l).property) u
      simp only [Subfield.coe_one,mul_one] at g
      unfold f
      convert g using 1
      ring
    simp only [div_eq_mul_inv] at h
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,ev,zero_mul,zero_sub] at h
    exact D.neg_mem_iff.mp h
  by_contra! no
  have other : ∑ l ∈ Finset.univ.erase i, f l ∈ D := by
    apply D.sum_mem
    intro l hl
    by_cases e : c l = 0
    · simp [f,e]
    have hg : z l / z i ∈ D := subset_span
      ⟨((hz l).div (hz i)).mono (Finset.subset_insert _ _),no l (Finset.mem_erase.mp hl).1 e⟩
    have g := offClass_mul s (show (c l).val.val ∈ s.small from (c l).property) hg
    unfold f
    rw [mul_comm]
    exact offClass_mul s (phase_mem s r (v l) _) g
  have own : f i ∈ D := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at total
    exact (D.add_mem_iff_right other).mp total
  unfold f at own
  rw [div_self (hz i).nz,mul_one] at own
  have hn : (c i).val.val ≠ 0 := fun e => hi (Subtype.ext (Subtype.ext e))
  exact mul_ne_zero hn (phase_ne s r hr (v i) _) (offClass_zero s input
    (s.small.mul_mem (c i).property (phase_mem s r (v i) _)) own)

end Crossings.Sharp
