module

public import CollatzRank.HankelRank
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Two solutions of the same recurrence have the same determinant multiplier
on their full-order Hankel squares. -/

@[expose] public section
namespace CollatzRank

open Matrix

variable {K : Type*}

def squareAt (u : ℕ → K) (m t : ℕ) : Matrix (Fin m) (Fin m) K :=
  hankel (fun n => u (t+n)) m m

@[simp] theorem squareAt_apply (u : ℕ → K) (m t : ℕ) (i j : Fin m) :
    squareAt u m t i j = u (t+(i.val+j.val)) := rfl

variable [Field K] {E : LinearRecurrence K} {u v : ℕ → K}

theorem squareAt_step (hu : E.IsSolution u) (t : ℕ) :
    squareAt u E.order (t+1) = LinearMap.toMatrix' E.tupleSucc * squareAt u E.order t := by
  ext i j
  change _ = (LinearMap.toMatrix' E.tupleSucc *ᵥ fun l => squareAt u E.order t l j) i
  rw [LinearMap.toMatrix'_mulVec, squareAt_apply]
  change _ = if h : i.val + 1 < E.order then squareAt u E.order t ⟨i.val+1,h⟩ j
    else ∑ l, E.coeffs l * squareAt u E.order t l j
  split
  · simp only [squareAt_apply]; congr 1; omega
  · rename_i hi
    rw [show t+1+(i.val+j.val) = (t+j.val)+E.order by omega, hu (t+j.val)]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [squareAt_apply, show t+(l.val+j.val) = t+j.val+l.val by omega]

theorem squareAt_det (hu : E.IsSolution u) (t : ℕ) :
    (squareAt u E.order t).det = (LinearMap.toMatrix' E.tupleSucc).det^t *
      (squareAt u E.order 0).det := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [squareAt_step hu, Matrix.det_mul, ih, pow_succ', mul_assoc]

theorem hankel_transport (hu : E.IsSolution u) (hv : E.IsSolution v) (t : ℕ) :
    (squareAt u E.order t).det * (squareAt v E.order 0).det =
      (squareAt v E.order t).det * (squareAt u E.order 0).det := by
  rw [squareAt_det hu t, squareAt_det hv t]
  ac_rfl

/-- The initial determinant is nonzero when the first m translates are independent. -/
theorem squareAt_zero_det_ne (hu : E.IsSolution u)
    (hmin : LinearIndependent K (fun i : Fin E.order => fun n : ℕ => u (n+i.val))) :
    (squareAt u E.order 0).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
      Matrix.mulVec_injective_iff, Fintype.linearIndependent_iff]
  intro c hc i
  let f (j : Fin E.order) (n : ℕ) := u (n+j.val)
  have hsol : ∑ j, c j • f j ∈ E.solSpace := by
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    intro n
    dsimp [f]
    rw [show n+E.order+j.val = n+j.val+E.order by omega, hu (n+j.val)]
    exact Finset.sum_congr rfl fun k _ => by rw [show n+j.val+k.val = n+k.val+j.val by omega]
  have he : ∑ j, c j • f j = 0 := by
    refine (E.eq_iff_eqOn_range_order _ _ hsol (E.solSpace.zero_mem)).mpr ?_
    intro n hn
    have hn' : n < E.order := Finset.mem_range.mp hn
    have h₀ := congrFun hc (⟨n,hn'⟩ : Fin E.order)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.col_apply, squareAt_apply, zero_add, f] using h₀
  exact Fintype.linearIndependent_iff.mp hmin c he i

theorem tupleSucc_injective (hm : 0 < E.order) (hn : E.coeffs ⟨0,hm⟩ ≠ 0) :
    Function.Injective E.tupleSucc := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have ht (j : Fin E.order) (hj : j.val ≠ 0) : w j = 0 := by
    let l : Fin E.order := ⟨j.val-1,by omega⟩
    have hl : l.val+1 < E.order := by dsimp [l]; omega
    have h := congrFun hw l
    simp only [LinearRecurrence.tupleSucc, LinearMap.coe_mk, AddHom.coe_mk, hl,
      dite_true, Pi.zero_apply] at h
    rw [show (⟨l.val+1,hl⟩ : Fin E.order) = j by ext; dsimp [l]; omega] at h
    exact h
  let l : Fin E.order := ⟨E.order-1,by omega⟩
  have hl : ¬l.val+1 < E.order := by dsimp [l]; omega
  have h := congrFun hw l
  simp only [LinearRecurrence.tupleSucc, LinearMap.coe_mk, AddHom.coe_mk,
    dite_eq_right hl, Pi.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem (⟨0,hm⟩ : Fin E.order) (Finset.mem_univ _)
    (fun j _ hj => by rw [ht j (by intro he; exact hj (Fin.ext he)), mul_zero])] at h
  funext j
  by_cases hj : j.val = 0
  · rw [show j = ⟨0,hm⟩ from Fin.ext hj]
    exact (mul_eq_zero.mp h).resolve_left hn
  · exact ht j hj

theorem squareAt_det_ne (hu : E.IsSolution u)
    (hmin : LinearIndependent K (fun i : Fin E.order => fun n : ℕ => u (n+i.val)))
    (hm : 0 < E.order) (hn : E.coeffs ⟨0,hm⟩ ≠ 0) (t : ℕ) :
    (squareAt u E.order t).det ≠ 0 := by
  have hd : (LinearMap.toMatrix' E.tupleSucc).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro a b h
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
    exact tupleSucc_injective hm hn h
  rw [squareAt_det hu]
  exact mul_ne_zero (pow_ne_zero t hd) (squareAt_zero_det_ne hu hmin)

end CollatzRank
