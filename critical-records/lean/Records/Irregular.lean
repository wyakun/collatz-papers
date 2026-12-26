module

public import Records.Cover

/-! An explicit exponentially small allowance for noncentral free-block counts, before imposing the terminal count. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Rees Real Exchange Exchange.FreeWord Matching Matching.Fibres Conditioning
variable {l d n : ℕ} {η K w : ℝ} {cs : List Cut}

lemma prob_flip (P : Bits d → Prop) :
    prob slope (fun x => ¬P x) = E slope (fun x => if P x then 0 else 1) := by
  apply E_congr
  intro x
  by_cases h : P x <;> simp [h]

lemma off_center (d : ℕ) : prob slope (fun x : Bits d => ¬central d (count x)) ≤ rare d := by
  have h := fee_sum d (rare d) le_rfl
  let f (s : ℕ) : ℝ := 2*rare d + if central d s then 0 else 1
  have he (s : ℕ) : fee d s (rare d) = atom slope d s * f s := by
    by_cases ht : central d s <;> simp [f,fee,ht]
    ring
  simp_rw [he] at h
  rw [atom_integral] at h
  unfold f at h
  rw [E_add,E_const] at h
  rw [prob_flip]
  linarith only [h]

def small (η : ℝ) (n : ℕ) := 2 * exp (-2*((1:ℝ)/60)^2*(η*n))

lemma Layout.irregular (g : Layout l cs) (h : g.Room η K n) :
    prob slope (fun x => ¬g.regular x) ≤ cs.length * small η n := by
  induction g with
  | nil => simp [Layout.regular]
  | @ext m cs g d ih =>
    simpa only [prob_flip,E_append m d,Layout.regular,joinPred_apply,E_const] using ih h
  | @block m cs g d i ih =>
    have h₁ := ih h.1
    have h₂ : prob slope (fun x : Bits d => ¬central d (count x)) ≤ small η n := by
      apply (off_center d).trans
      unfold small rare
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.2.2.1 (by norm_num))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply le_trans _ (add_le_add h₁ h₂)
    rw [prob_flip,E_append]
    simp only [Layout.regular,joinPred_apply]
    rw [prob_flip,prob_flip]
    let f (x : Bits m) : ℝ := if g.regular x then 0 else 1
    let z (y : Bits d) : ℝ := if central d (count y) then 0 else 1
    apply le_trans _ (show E slope (fun x => f x + E slope z) ≤ E slope f + E slope z by
      rw [E_add,E_const])
    unfold f z
    apply E_mono slope_bias
    intro x
    by_cases hr : g.regular x
    · simp [hr]
    have ht := prob_nonneg slope_bias (fun y : Bits d => ¬central d (count y))
    rw [prob_flip] at ht
    simpa [hr] using ht

lemma charge_mono (E : Bits l → Prop) (hw : 0 ≤ w) {A B : Bits l → Prop}
    (h : ∀ x, A x → B x) : charge E w A ≤ charge E w B :=
  add_le_add (prob_mono slope_bias (fun x hx => ⟨h x hx.1,hx.2⟩))
    (mul_le_mul_of_nonneg_left (prob_mono slope_bias h) hw)

lemma Layout.irregular_charge (g : Layout l cs) (h : g.Room η K n)
    (E : Bits l → Prop) :
    charge E (volume cs) (fun x => ¬g.regular x) ≤ 2 * (cs.length * small η n) := by
  have he : prob slope (fun x => ¬g.regular x ∧ E x) ≤ prob slope (fun x => ¬g.regular x) :=
    prob_mono slope_bias (fun _ hx => hx.1)
  have ht := mul_le_of_le_one_left (prob_nonneg slope_bias (fun x => ¬g.regular x)) (g.width h).2
  unfold charge
  linarith only [g.irregular h,he,ht]

end
end Collatz.B2
