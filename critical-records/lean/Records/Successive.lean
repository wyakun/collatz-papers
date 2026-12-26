module

public import Records.Joint

/-! A product estimate by integration on the unconditioned bit string.
At the last block the earlier test is an indicator in the local bound.
At an exterior string both the count and the shift are retained. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Exchange Exchange.FreeWord Matching Matching.Fibres
open Conditioning Fourier Filter Finset Classical
open GapLaw (radius radius_pos loss)

noncomputable section

variable {d m s p : ℕ} {cs : List Cut} {i : Cut} {J : MatchingAt} {B v δ : ℝ}

lemma swap_prob (U : Bits m → Bits d → Prop) :
    E slope (fun x => prob slope (U x)) = E slope (fun y => prob slope (fun x => U x y)) :=
  E_swap (fun x y => if U x y then 1 else 0)

lemma joint_tail (o : Sides) (F : Bits (m+d) → Prop)
    (ih : ∀ y : Bits d, joint o cs (fun x : Bits m => F (Fin.append x y)) δ) :
    joint o cs F δ := by
  intro c Z
  unfold withTests
  rw [double_expect,double_expect F,← E_mul,← E_const (n := d) slope (volume cs * _)]
  apply mean_error
  intro y
  simp only [checks_append]
  exact ih y (count y+c) (Z+N m*M c*num y)

lemma budget_pos (hδ : 0 ≤ δ) (r : ℕ) : 0 ≤ budget r δ :=
  sub_nonneg.mpr (one_le_pow₀ (by linarith))

lemma joint_upper {L : Bits m → Prop} {o : Sides}
    (h : joint o cs L δ) (hw : 0 ≤ volume cs) (c Z : ℕ) :
    withTests o cs c Z L ≤ volume cs * (1+δ)^cs.length := by
  have ht := (abs_le.mp (h c Z)).2
  unfold budget at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (prob_le_one slope_bias L) hw]

lemma join_errors {a b t v w : ℝ} {r : ℕ} (hw : 0 ≤ w)
    (ha : |a-w*b| ≤ w*δ*(v*(1+δ)^r)) (hb : |b-v*t| ≤ v*budget r δ) :
    |a-w*v*t| ≤ w*v*budget (r+1) δ := by
  rw [show a-w*v*t = (a-w*b)+w*(b-v*t) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hw]
  apply (add_le_add ha (mul_le_mul_of_nonneg_left hb hw)).trans
  unfold budget
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem joint_step (o : Sides) (hf : FibreAt J B v δ d) (hδ : 0 ≤ δ)
    (hd : 0 < d) (hb : i.b=m+d+p) (hm : ((m+i.h:ℕ):ℝ) ≤ B*d)
    (hp : (p:ℝ) ≤ B*d) (hl : 1/radius v d ≤ i.width) (hu : i.width ≤ 1)
    (old : ∀ j ∈ cs, j.b ≤ m) (hv : 0 ≤ volume cs)
    (F : Bits (m+d) → Prop) (L : Bits m → Prop)
    (hr : ∀ x y, F (Fin.append x y) → L x ∧ central d (count y))
    (hfz : ∀ x : Bits m, frozen J (fun y : Bits d => F (Fin.append x y)))
    (hL : joint o cs L δ)
    (ih : ∀ y : Bits d, joint o cs (fun x : Bits m => F (Fin.append x y)) δ) :
    joint o (i::cs) F δ := by
  intro c Z
  have hw := (one_div_pos.mpr (radius_pos v d)).le.trans hl
  rw [show volume (i::cs)=i.width*volume cs by simp [volume],List.length_cons]
  apply join_errors (b := withTests o cs c Z F) hw _ (joint_tail o F ih c Z)
  let A (x : Bits m) (s : ℕ) := L x ∧ checks o cs (s+c) Z x
  let P (x : Bits m) (y : Bits d) := F (Fin.append x y) ∧ checks o cs c Z (Fin.append x y)
  have he (x : Bits m) :
      |prob slope (fun y : Bits d => F (Fin.append x y) ∧
        checks o (i::cs) c Z (Fin.append x y)) - i.width * prob slope (P x)| ≤
        (i.width*δ)*prob slope (fun y : Bits d => A x (count y)) := by
    have hz : frozen J (P x) := by
      rintro y z hc ht ⟨hy,h⟩
      refine ⟨hfz x y z hc ht hy,?_⟩
      rwa [checks_old o old,← hc,← checks_old o old]
    have hr' (y : Bits d) (hy : P x y) : central d (count y) ∧ A x (count y) :=
      ⟨(hr x y hy.1).2,(hr x y hy.1).1,(checks_old o old _ _ _ _).mp hy.2⟩
    rw [prob_congr slope (R := fun y : Bits d =>
      P x y ∧ checks o [i] c Z (Fin.append x y)) (by
        intro y
        simp [P,checks,and_left_comm,and_comm])]
    exact last_masked hf hδ hd hb hm hp hl hu o x c Z (P x) (A x) hz hr'
  have hx := mean_error _ _ _ he
  have ht : E slope (fun x : Bits m =>
       prob slope (fun y : Bits d => A x (count y))) ≤ volume cs * (1+δ)^cs.length := by
    rw [swap_prob (fun x (y : Bits d) => A x (count y)),← E_const (n := d) slope (volume cs * _)]
    apply E_mono slope_bias
    intro y
    exact joint_upper hL hv (count y+c) Z
  rw [E_mul,E_mul (c := i.width*δ)] at hx
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (mul_nonneg hw hδ))
  unfold withTests prob
  rw [E_append,E_append m d]
  exact hx

end
end Collatz.B2
