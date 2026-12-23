module

public import Collatz.Local.Averages
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

variable {n m k j r : ℕ} {a u : R} {f : R[X]}

lemma linear_factor (f : R[X]) (a : R) : ∃ g : R[X],
    (∀ x : R, f.eval x = f.eval a + (x-a) * g.eval x) ∧
      g.eval a = f.derivative.eval a := by
  obtain ⟨g,hg⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := a)
  refine ⟨g,fun x => ?_,?_⟩
  · have h := congrArg (eval x) hg
    simp only [eval_sub,eval_C,eval_mul,eval_X] at h
    rw [← h]
    abel
  · have h := congrArg (fun p : R[X] => p.derivative.eval a) hg
    simpa [derivative_sub,derivative_mul] using h.symm

/-- The coefficient of the linear term is a unit and all other
    nonconstant terms are divisible by two. -/
lemma iso_linear (h : IsUnit u) (g : R[X]) : Iso (fun x => u*x + 2*g.eval x) := by
  intro x y n
  obtain ⟨p,hp,-⟩ := linear_factor g y
  have hu : IsUnit (u+2*p.eval x) := by
    apply (agree_unit _).mpr
    exact (show Agree 1 (u+2*p.eval x) u from by simpa using agree_add u (p.eval x) 1).trans
      ((agree_unit _).mp h)
  dsimp only
  rw [agree_dvd, agree_dvd, hp x,
    show u*x + 2*(g.eval y + (x-y)*p.eval x) - (u*y + 2*g.eval y)
      = (x-y)*(u+2*p.eval x) by ring, hu.dvd_mul_right]

lemma zoom_of_linear (h : IsUnit u) (g : R[X])
    (hf : ∀ x : R, f.eval (a+2^n*x) = f.eval a + 2^m * (u*x + 2*g.eval x)) :
    Zoom f.eval a n m := ⟨_, iso_linear h g, hf⟩

theorem regular_zoom (hu : IsUnit u) (hf : f.derivative.eval a = 2^j*u) (hn : j < n) :
    Zoom f.eval a n (n+j) := by
  obtain ⟨g,hg,hg'⟩ := linear_factor f a
  obtain ⟨p,hp,-⟩ := linear_factor g a
  refine zoom_of_linear hu
    (C (2^(n-j-1)) * X^2 * p.comp (C a + C (2^n)*X)) ?_
  intro x
  rw [hg (a+_),hp (a+_),hg',hf,add_sub_cancel_left]
  simp only [eval_mul,eval_pow,eval_X,eval_C,eval_comp,eval_add]
  have he : (2:R)^n = 2^j * 2 * 2^(n-j-1) := by
    rw [← pow_succ, ← pow_add,show j+1+(n-j-1)=n by omega]
  rw [pow_add]
  linear_combination (x^2 * p.eval (a+2^n*x) * 2^n) * he

lemma pow_unit {z : R} (h : z ≠ 0) : ∃ u : R, IsUnit u ∧ z = 2^z.valuation * u := by
  refine ⟨_,(unitCoeff h).isUnit,?_⟩
  simpa only [Nat.cast_ofNat,mul_comm] using unitCoeff_spec h

lemma zoom_at_regular (h : f.derivative.eval a ≠ 0)
    (hn : (f.derivative.eval a).valuation < n) :
    Zoom f.eval a n (n+(f.derivative.eval a).valuation) := by
  obtain ⟨u,hu,he⟩ := pow_unit h
  exact regular_zoom hu he hn

/-- The local degree at a parameter, including regular parameters. -/
def mult (f : R[X]) (a : R) : ℕ := rootMultiplicity a (f - C (f.eval a))

theorem local_ne (hf : 0 < f.natDegree) (a : R) : f - C (f.eval a) ≠ 0 := by
  intro h
  have he := natDegree_sub_C (p := f) (a := f.eval a)
  rw [h, natDegree_zero] at he
  omega

theorem mult_pos (hf : 0 < f.natDegree) (a : R) : 0 < mult f a :=
  (rootMultiplicity_pos (local_ne hf a)).mpr (by simp [IsRoot.def])

theorem local_factor (hf : 0 < f.natDegree) (a : R) :
    ∃ g : R[X], f - C (f.eval a) = (X-C a)^mult f a * g ∧ g.eval a ≠ 0 := by
  obtain ⟨g,he,hr⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (local_ne hf a) a
  exact ⟨g,he,mt dvd_iff_isRoot.mpr hr⟩

theorem critical_iff (hf : 0 < f.natDegree) (a : R) :
    f.derivative.eval a = 0 ↔ 2 ≤ mult f a := by
  obtain ⟨g,he,hg⟩ := local_factor hf a
  have hp := mult_pos hf a
  have h := congrArg (fun p : R[X] => p.derivative.eval a) he
  rw [derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_X_sub_C_pow] at h
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_sub,sub_self,
    zero_pow hp.ne',zero_mul,add_zero] at h
  rw [h]
  by_cases hm : 2 ≤ mult f a
  · simp [zero_pow (show mult f a - 1 ≠ 0 by omega),hm]
  simp [show mult f a = 1 by omega,hg]

lemma mult_of_factor {g : R[X]} (hg : g.eval a ≠ 0)
    (h : f - C (f.eval a) = (X-C a)^r*g) : mult f a = r := by
  have hn : g ≠ 0 := by intro e; simp [e] at hg
  have hd : ∀ i : ℕ, rootMultiplicity a ((X-C a)^i) = i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,rootMultiplicity_mul (by simp [X_sub_C_ne_zero]),ih,
        rootMultiplicity_X_sub_C,ite_eq_left rfl]
  unfold mult
  rw [h,rootMultiplicity_mul (by simp [X_sub_C_ne_zero,hn]),hd,rootMultiplicity_eq_zero hg,
    add_zero]

/-- Factoring out the local degree and the content leaves a monomial
    with a controlled perturbation. -/
theorem shell_poly (hf : 0 < f.natDegree) (a : R) :
    ∃ (c : ℕ) (A : R), IsUnit A ∧ ∀ k ≥ c, ∃ p : R[X], ∀ z : R,
      f.eval (a+2^k*z) = f.eval a + 2^(mult f a*k+c) *
        (A*z^mult f a + 2^(k-c)*p.eval z) := by
  obtain ⟨g,he,hg⟩ := local_factor hf a
  obtain ⟨A,hA,ha⟩ := pow_unit hg
  obtain ⟨p,hp,-⟩ := linear_factor g a
  let c := (g.eval a).valuation
  refine ⟨c,A,hA,fun k hk => ⟨X^mult f a * X * p.comp (C a+C (2^k)*X),fun z => ?_⟩⟩
  have H := congrArg (eval (a+2^k*z)) he
  rw [eval_sub, eval_C, eval_mul, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_left,
    hp (a+_), ha, add_sub_cancel_left] at H
  rw [← sub_eq_iff_eq_add', H]
  simp only [eval_mul,eval_pow,eval_X,eval_C,eval_comp,eval_add]
  rw [mul_pow, ← pow_mul, Nat.mul_comm k, pow_add]
  have h2 : (2:R)^c * 2^(k-c) = 2^k := by rw [← pow_add,Nat.add_sub_of_le hk]
  change (2:R)^(mult f a*k) * z^mult f a *
    (2^c*A+2^k*z*p.eval (a+2^k*z)) = _
  linear_combination -(2:R)^(mult f a*k) * z^mult f a * z * p.eval (a+2^k*z) * h2

theorem unit_zoom {A z : R} (hA : IsUnit A) (hz : IsUnit z) (p : R[X])
    (hr : 0 < r) (hj : (r:R).valuation < j) :
    Zoom (C A * X^r + C (2^j)*p).eval z
      ((r:R).valuation+1) ((r:R).valuation+1+(r:R).valuation) := by
  obtain ⟨u,hu,he⟩ := pow_unit (by exact_mod_cast hr.ne' : (r:R) ≠ 0)
  let e := (r:R).valuation
  let v := A * u * z^(r-1)
  let w := 2^(j-e-1) * p.derivative.eval z
  have hv : IsUnit v := (hA.mul hu).mul (hz.pow _)
  have hw : IsUnit (v+2*w) := by
    apply (agree_unit _).mpr
    exact (show Agree 1 (v+2*w) v from by simpa using agree_add v w 1).trans
      ((agree_unit _).mp hv)
  refine regular_zoom hw ?_ (Nat.lt_succ_self e)
  rw [map_add,derivative_C_mul_X_pow,derivative_C_mul,
    eval_add,eval_mul,eval_mul,eval_C,eval_pow,eval_X,eval_C]
  have h2 : (2:R)^e * 2 * 2^(j-e-1) = 2^j := by
    rw [← pow_succ, ← pow_add, show e+1+(j-e-1) = j by unfold e; omega]
  unfold v w e at *
  linear_combination A*z^(r-1)*he - p.derivative.eval z * h2

lemma Zoom.compose {z : R} {p : R[X]} (h : Zoom p.eval z n m)
    (he : ∀ y, f.eval (a+2^k*y) = f.eval a + 2^j*p.eval y) :
    Zoom f.eval (a+2^k*z) (k+n) (j+m) := by
  obtain ⟨u,hu,ht⟩ := h
  refine ⟨u,hu,fun v => ?_⟩
  change f.eval (a+2^k*z+2^(k+n)*v) = f.eval (a+2^k*z) + 2^(j+m)*u v
  rw [show a + 2^k*z + 2^(k+n)*v = a + 2^k*(z+2^n*v) by ring,
    he, he, show p.eval (z+2^n*v) = _ from ht v]
  ring

def Critical (f : R[X]) : Set R := {a | f.derivative.eval a = 0}

theorem critical_finite (hf : 0 < f.natDegree) : (Critical f).Finite :=
  finite_setOfPred_isRoot (derivative_ne_zero.mpr hf.ne')

lemma isolated (hf : 0 < f.natDegree) (a : R) :
    ∀ᶠ k in atTop, ∀ y, Agree k y a → y ≠ a → y ∉ Critical f := by
  have h : ∀ᶠ k in atTop, ∀ y ∈ Critical f, y ≠ a → ¬Agree k y a := by
    apply (critical_finite hf).eventually_all.mpr
    intro y _
    by_cases e : y = a
    · simp [e]
    have hn : ¬∀ k, Agree k y a := mt ext_of_toZModPow.mp e
    obtain ⟨k,hk⟩ := not_forall.mp hn
    filter_upwards [eventually_ge_atTop k] with n hn _ ha
    exact hk (ha.mono hn)
  exact h.mono (fun _ hk y he hy hcrit => hk y hcrit hy he)

def branch (a : R) (k i : ℕ) : R := a+2^k+2^(k+1)*(i:R)

lemma branch_eq (a : R) (k i : ℕ) :
    branch a k i = a + 2^k*(1+2*(i:R)) := by rw [branch]; ring

lemma branch_unit (i : ℕ) : IsUnit (1+2*(i:R)) :=
  (agree_unit _).mpr (by simpa using agree_add 1 (i:R) 1)

lemma branch_out (a : R) (k i : ℕ) : ¬Agree (k+1) (branch a k i) a := by
  rw [branch_eq]
  intro h
  have ht := (agree_shift a _ 0 k 1).mp
    (show Agree (k+1) (a+2^k*(1+2*(i:R))) (a+2^k*0) by simpa using h)
  exact not_agree_one (ht.symm.trans ((agree_unit _).mp (branch_unit i)))

/-- Uniform data for all sufficiently deep annuli at a center. -/
structure Charts (f : R[X]) (a : R) (K c e : ℕ) : Prop where
  pos : 0 < K
  chart : ∀ k ≥ K, ∀ i : ℕ, Zoom f.eval (branch a k i) (k+1+e)
    (mult f a*k + (c+2*e+1))
  contact : ∀ k ≥ K, ∀ z : R, Agree k z a → Agree (mult f a*k+c) (f.eval z) (f.eval a)
  regular : ∀ k ≥ K, ∀ i : ℕ, ∀ z, Agree (k+1+e) z (branch a k i) → z ∉ Critical f

theorem charts (hf : 0 < f.natDegree) (a : R) : ∃ K c e, Charts f a K c e := by
  obtain ⟨c,A,hA,h⟩ := shell_poly hf a
  let e := (mult f a:R).valuation
  obtain ⟨M,hM⟩ := eventually_atTop.1 (isolated hf a)
  let K := M+c+e+1
  refine ⟨K,c,e,by unfold K; omega,?_,?_,?_⟩
  · intro k hk i
    obtain ⟨p,hp⟩ := h k (by unfold K at hk; omega)
    have hz := unit_zoom hA (branch_unit i) p (mult_pos hf a)
      (show e < k-c by unfold K at hk; omega)
    have he : ∀ y : R, f.eval (a+2^k*y) =
        f.eval a + 2^(mult f a*k+c) *
          (C A * X^mult f a + C (2^(k-c))*p).eval y := by
      intro y
      simp only [hp y,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    rw [branch_eq,show k+1+e = k+(e+1) by omega,
      show mult f a*k+(c+2*e+1) = mult f a*k+c+(e+1+e) by omega]
    exact hz.compose he
  · intro k hk z hz
    obtain ⟨p,hp⟩ := h k (by unfold K at hk; omega)
    obtain ⟨u,rfl⟩ := hz.offset
    rw [hp]
    exact agree_add _ _ _
  · intro k hk i z hz
    apply hM k (by unfold K at hk; omega) z
    · apply (hz.mono (show k ≤ k+1+e by omega)).trans
      rw [branch_eq]
      exact agree_add _ _ _
    intro he
    subst z
    exact branch_out a k i (hz.symm.mono (by omega))

end

end Collatz.Local
