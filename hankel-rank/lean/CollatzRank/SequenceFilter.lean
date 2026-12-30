module

public import CollatzRank.HankelTransport
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.OfFn

/-! Forward shifts and minimal annihilators of one-sided sequences.
All recurrence coefficients act in ascending degree. A vanishing constant coefficient is allowed. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

def forward (K : Type*) [Field K] : Module.End K (ℕ → K) where
  toFun u t := u (t+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act (p : K[X]) : Module.End K (ℕ → K) := aeval (forward K) p

theorem act_mul (p q : K[X]) (u : ℕ → K) : act (p*q) u = act p (act q u) := by
  rw [act, map_mul]
  rfl

@[simp] theorem act_X_pow (k : ℕ) (u : ℕ → K) (t : ℕ) :
    act (X^k) u t = u (t+k) := by
  rw [act, map_pow, aeval_X]
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((forward K)^k) u (t+1) = _
    rw [ih, show t+1+k = t+(k+1) by omega]

theorem act_monomial (a : K) (n : ℕ) (u : ℕ → K) (t : ℕ) :
    act (monomial n a) u t = a * u (t+n) := by
  rw [← C_mul_X_pow_eq_monomial, act_mul]
  change aeval (forward K) (C a) (act (X^n) u) t = _
  rw [aeval_C, Algebra.algebraMap_eq_smul_one]
  change a * act (X^n) u t = _
  rw [act_X_pow]

theorem act_ofFn [DecidableEq K] {n : ℕ} (v : Fin n → K) (u : ℕ → K) (t : ℕ) :
    act (ofFn n v) u t = ∑ j, v j * u (t+j.val) := by
  rw [ofFn_eq_sum_monomial, act, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => act_monomial (v j) j.val u t

theorem act_range (p : K[X]) (u : ℕ → K) (t : ℕ) {n : ℕ} (hn : p.natDegree < n) :
    act p u t = ∑ j ∈ Finset.range n, p.coeff j * u (t+j) := by
  conv_lhs => rw [p.as_sum_range' _ hn]
  rw [act, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => act_monomial (p.coeff j) j u t

def recPoly (p : K[X]) : LinearRecurrence K where
  order := p.natDegree
  coeffs i := -(p.leadingCoeff)⁻¹ * p.coeff i.val

theorem act_eq_zero_at {p : K[X]} (hp : p ≠ 0) (u : ℕ → K) (t : ℕ) :
    act p u t = 0 ↔ u (t+(recPoly p).order) =
      ∑ j, (recPoly p).coeffs j * u (t+j.val) := by
  rw [act_range _ _ _ (Nat.lt_succ_self _), Finset.sum_range_succ, ← leadingCoeff]
  simp only [recPoly, mul_assoc, ← Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * u (t+i)) p.natDegree]
  have hn := leadingCoeff_ne_zero.mpr hp
  rw [neg_mul, ← mul_neg, eq_inv_mul_iff_mul_eq₀ hn, add_comm _ (p.leadingCoeff * _), eq_neg_iff_add_eq_zero]
  rfl

theorem act_eq_zero {p : K[X]} (hp : p ≠ 0) (u : ℕ → K) :
    act p u = 0 ↔ (recPoly p).IsSolution u := by
  rw [funext_iff]
  exact forall_congr' fun t => act_eq_zero_at hp u t

theorem act_unique {p : K[X]} (hp : p ≠ 0) {u : ℕ → K}
    (h : act p u = 0) (hz : ∀ t < p.natDegree, u t = 0) : u = 0 := by
  apply ((recPoly p).eq_iff_eqOn_range_order _ _ ((act_eq_zero hp u).mp h)
    (recPoly p).solSpace.zero_mem).mpr
  intro i hi
  exact hz i (Finset.mem_range.mp hi)

theorem extend_window {p : K[X]} (hp : p ≠ 0) (u : ℕ → K) (n : ℕ)
    (h : ∀ t < n, act p u t = 0) :
    ∃ v : ℕ → K, act p v = 0 ∧ ∀ j < n + p.natDegree, v j = u j := by
  let E := recPoly p
  let v := E.mkSol (fun j => u j.val)
  have hv : E.IsSolution v := E.is_sol_mkSol _
  refine ⟨v, (act_eq_zero hp _).mpr hv, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases he : j < E.order
    · exact E.mkSol_eq_init (fun i => u i.val) ⟨j,he⟩
    · change j < n + E.order at hj
      let t := j - E.order
      have ht : t + E.order = j := by dsimp [t]; omega
      have hu := (act_eq_zero_at hp u t).mp (h t (by omega))
      rw [← ht, hv t, hu]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [ih (t+i.val) (by omega) (by change t+i.val < n+E.order; omega)]

def shiftIdeal (u : ℕ → K) : Ideal K[X] where
  carrier := {p | act p u = 0}
  zero_mem' := by simp [act]
  add_mem' {p q} hp hq := by
    change act p u = 0 at hp
    change act q u = 0 at hq
    change act (p+q) u = 0
    simp only [act, map_add, LinearMap.add_apply] at *
    rw [hp, hq, add_zero]
  smul_mem' a p hp := by
    change act p u = 0 at hp
    change act (a*p) u = 0
    rw [act_mul, hp, map_zero]

structure LeastFilter (u : ℕ → K) (p : K[X]) : Prop where
  nonzero : p ≠ 0
  kills : act p u = 0
  divides : ∀ q, act q u = 0 → p ∣ q

theorem least_filter_exists {u : ℕ → K} {q : K[X]} (hq : q ≠ 0) (h : act q u = 0) :
    ∃ p : K[X], LeastFilter u p := by
  let I := shiftIdeal u
  let p := Submodule.IsPrincipal.generator I
  have hd (z : K[X]) (hz : act z u = 0) : p ∣ z :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hz
  exact ⟨p, ⟨ne_zero_of_dvd_ne_zero hq (hd q h),
    Submodule.IsPrincipal.generator_mem I, hd⟩⟩

theorem LeastFilter.remove {u : ℕ → K} {p f g : K[X]} (h : LeastFilter u p)
    (he : p = f*g) : LeastFilter (act g u) f := by
  have hn : f*g ≠ 0 := he ▸ h.nonzero
  refine ⟨left_ne_zero_of_mul hn, ?_, ?_⟩
  · rw [← act_mul, ← he, h.kills]
  · intro q hq
    rw [← act_mul] at hq
    have hd := h.divides _ hq
    rw [he] at hd
    exact (mul_dvd_mul_iff_right (right_ne_zero_of_mul hn)).mp hd

theorem LeastFilter.independent {u : ℕ → K} {p : K[X]} (h : LeastFilter u p) :
    LinearIndependent K (fun j : Fin p.natDegree => fun t : ℕ => u (t+j.val)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he : act (ofFn p.natDegree c) u = 0 := by
    funext t
    rw [act_ofFn]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc t
  have hz : ofFn p.natDegree c = 0 := by
    by_contra hn
    exact (not_lt_of_ge (natDegree_le_of_dvd (h.divides _ he) hn))
      (ofFn_natDegree_lt (by have := i.isLt; omega) c)
  have hcz := injective_ofFn _ (hz.trans (ofFn_zero _).symm)
  exact congrFun hcz i

theorem LeastFilter.isSolution {u : ℕ → K} {p : K[X]} (h : LeastFilter u p) :
    (recPoly p).IsSolution u := (act_eq_zero h.nonzero u).mp h.kills

theorem LeastFilter.det_ne {u : ℕ → K} {p : K[X]} (h : LeastFilter u p)
    (hm : 0 < p.natDegree) (hp : p.coeff 0 ≠ 0) (i : ℕ) :
    (squareAt u p.natDegree i).det ≠ 0 := by
  exact squareAt_det_ne h.isSolution h.independent hm
    (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr h.nonzero))) hp) i

end
end CollatzRank
