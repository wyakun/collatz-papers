module

public import CollatzRank.BranchFilter
public import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! Separate the periodic component before multiplying the i-th term by 2^i.
No assumption on simplicity or a nonzero constant coefficient is made. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

def timesTwo (v : ℕ → ℚ) (i : ℕ) : ℚ := 2^i*v i

theorem timesTwo_filter {v : ℕ → ℚ} {q : ℚ[X]} (h : act q v = 0) :
    act (q.scaleRoots 2) (timesTwo v) = 0 := by
  funext t
  have he : act q v t = 0 := congrFun h t
  rw [act_range q v t (Nat.lt_succ_self _)] at he
  rw [act_range _ _ t (n := q.natDegree+1) (by simp),Pi.zero_apply]
  refine Eq.trans (b := 2^(q.natDegree+t) *
    ∑ j ∈ Finset.range (q.natDegree+1), q.coeff j * v (t+j)) ?_ (by rw [he,mul_zero])
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [coeff_scaleRoots,timesTwo,mul_assoc,← mul_assoc _ _ (v _),← pow_add,
    show q.natDegree-j+(t+j) = q.natDegree+t by omega]
  ring

theorem timesTwo_binomial {v : ℕ → ℚ} {h p : ℕ}
    (hy : act (X^p-C (3^h/2^p)) v = 0) :
    act (ratPoly (X^p-C (3^h))) (timesTwo v) = 0 := by
  have he := act_period 0 p (3^h/2^p) v
  simp only [pow_zero,one_mul,zero_add,hy,Pi.zero_apply] at he
  have he' : ratPoly (X^p-C (3^h)) = X^0*(X^p-C (3^h)) := by
    simp only [ratPoly,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,pow_zero,one_mul]
    congr 2
    simp
  funext t
  rw [he',act_period,zero_add,zero_add,timesTwo,timesTwo,add_comm p t]
  have ht : v (t+p) = (3^h/2^p)*v t := by
    rw [add_comm]; exact sub_eq_zero.mp (he t).symm
  rw [ht, pow_add, Pi.zero_apply]
  field_simp
  ring

/-- The first integer polynomial divides the periodic filter.
The second kills the rescaled residual and has odd constant coefficient. -/
theorem state_filters {y : ℕ → ℚ} {q : ℚ[X]} {s p h : ℕ}
    (hq : LeastFilter y q)
    (hw : act ((X^s*(X^p-C (3^h/2^p)))*(X^p-1)) y = 0) :
    ∃ A B : ℤ[X], A ∣ X^s*(X^p-C 1) ∧ B ∣ X^p-C (3^h) ∧
      A.natDegree+B.natDegree ≤ q.natDegree ∧ B ≠ 0 ∧
      act (ratPoly B) (timesTwo (act (ratPoly A) y)) = 0 := by
  let g : ℚ[X] := X^p-C (3^h/2^p)
  let f : ℤ[X] := X^s*(X^p-C 1)
  have h₁ : act (ratPoly f) (act g y) = 0 := by
    have hef : ratPoly f = X^s*(X^p-1) := by simp [ratPoly,f]
    rw [hef, ← act_mul,show X^s*(X^p-1)*g = X^s*g*(X^p-1) by ring]
    exact hw
  have h₂ : act q (act g y) = 0 := by
    rw [← act_mul,mul_comm,act_mul,hq.kills,map_zero]
  obtain ⟨A,hA,ha⟩ := least_integer_filter hq.nonzero h₂
  have ha' := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast A f hA).mpr
    (ha.divides _ h₁)
  obtain ⟨R,hR⟩ := ha.divides _ h₂
  have hR₀ : R ≠ 0 := by intro e; exact hq.nonzero (by rw [hR,e,mul_zero])
  let v := act (ratPoly A) y
  have hv : act R v = 0 := by
    rw [show v = act (ratPoly A) y from rfl, ← act_mul,mul_comm,← hR,hq.kills]
  have hv' : act g v = 0 := by
    rw [show v = act (ratPoly A) y from rfl,← act_mul,mul_comm,act_mul,ha.kills]
  obtain ⟨B,hB,hb⟩ := least_integer_filter (scaleRoots_ne_zero hR₀ _) (timesTwo_filter hv)
  have hdeg := natDegree_le_of_dvd (hb.divides _ (timesTwo_filter hv))
    (scaleRoots_ne_zero hR₀ _)
  rw [ratPoly_degree, natDegree_scaleRoots] at hdeg
  refine ⟨A,B,ha',?_,?_,ratPoly_ne.mp hb.nonzero,hb.kills⟩
  · exact (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast B _ hB).mpr
      (hb.divides _ (timesTwo_binomial hv'))
  · rw [hR,natDegree_mul ha.nonzero hR₀,ratPoly_degree]
    omega

end
end CollatzRank
