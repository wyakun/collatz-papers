module
public import Crossings.Gap.Exchange

/-! Multiplicative comparison of evaluations at a fixed place. -/
@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

variable {I : Type}

theorem w_monomial (v : V) (u : I → L) (hu : ∀ i, u i ≠ 0) (d : I →₀ ℕ) :
    D.w v (d.prod fun i n => u i ^ n) = d.sum (fun i n => (n:ℝ) * D.w v (u i)) := by
  rw [Finsupp.prod,Finsupp.sum,D.w_prod _ _ _ (fun i _ => pow_ne_zero _ (hu i))]
  simp only [D.w_pow]

theorem strict_sum (v : V) (r : ℝ) (s : Finset I) (f : I → L)
    (h : ∀ i ∈ s, f i = 0 ∨ r < D.w v (f i)) :
    (∑ i ∈ s, f i) = 0 ∨ r < D.w v (∑ i ∈ s, f i) :=
  or_iff_not_imp_left.mpr <| show (∑ i ∈ s, f i) ∈ D.above v r from
    (D.above v r).sum_mem (fun i hi hn => (h i hi).resolve_left hn)

theorem strict_smul_sum (v : V) (r : ℝ) (s : Finset I) (c : I → K) (f : I → L)
    (h : ∀ i ∈ s, f i = 0 ∨ r < D.w v (f i)) :
    (∑ i ∈ s, c i • f i) = 0 ∨ r < D.w v (∑ i ∈ s, c i • f i) :=
  or_iff_not_imp_left.mpr <| show (∑ i ∈ s, c i • f i) ∈ D.above v r from
    (D.above v r).sum_mem (fun i hi =>
      (D.above v r).smul_mem (c i) (fun hn => (h i hi).resolve_left hn))

theorem strict_smul_sub (v : V) (r : ℝ) (s : Finset I) (c : I → K) (x u : I → L)
    (h : ∀ i ∈ s, x i - u i = 0 ∨ r < D.w v (x i - u i)) :
    let z := (∑ i ∈ s, c i • x i) - ∑ i ∈ s, c i • u i
    z = 0 ∨ r < D.w v z := by
  simpa only [smul_sub,Finset.sum_sub_distrib] using
    D.strict_smul_sum v r s c (fun i => x i - u i) h

/-- Equality of leading terms at a given place. -/
def SameLeading (v : V) (u x : L) : Prop :=
  u ≠ 0 ∧ x ≠ 0 ∧ D.w v x = D.w v u ∧ (x - u = 0 ∨ D.w v u < D.w v (x - u))

theorem sameLeading_one (v : V) : D.SameLeading v 1 1 :=
  ⟨one_ne_zero, one_ne_zero, rfl, Or.inl (sub_self _)⟩

theorem sameLeading_mul {v : V} {u x t y : L}
    (h : D.SameLeading v u x) (k : D.SameLeading v t y) : D.SameLeading v (u*t) (x*y) := by
  obtain ⟨hu,hx,hw,hs⟩ := h
  obtain ⟨ht,hy,hz,hk⟩ := k
  refine ⟨mul_ne_zero hu ht,mul_ne_zero hx hy,?_,?_⟩
  · rw [D.w_mul v _ _ hx hy,D.w_mul v _ _ hu ht,hw,hz]
  rw [D.w_mul v _ _ hu ht]
  let P := D.above v (D.w v u + D.w v t)
  have a : x*(y-t) ∈ P := by
    intro hn
    have ne := (mul_ne_zero_iff.mp hn).2
    rw [D.w_mul v _ _ hx ne,hw]
    exact add_lt_add_right (hk.resolve_left ne) _
  have b : (x-u)*t ∈ P := by
    intro hn
    have ne := (mul_ne_zero_iff.mp hn).1
    rw [D.w_mul v _ _ ne ht]
    exact add_lt_add_left (hs.resolve_left ne) _
  have c := P.add_mem a b
  rw [show x*(y-t)+(x-u)*t = x*y-u*t by ring] at c
  exact or_iff_not_imp_left.mpr c

theorem sameLeading_pow {v : V} {u x : L} (h : D.SameLeading v u x) (n : ℕ) :
    D.SameLeading v (u^n) (x^n) := by
  induction n with
  | zero => simpa using D.sameLeading_one v
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact D.sameLeading_mul ih h

theorem sameLeading_prod {v : V} {u x : I → L} (s : Finset I)
    (h : ∀ i, D.SameLeading v (u i) (x i)) :
    D.SameLeading v (∏ i ∈ s, u i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.sameLeading_one v
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact D.sameLeading_mul (h i) ih

theorem strict_monomial (v : V) (u x : I → L) (hu : ∀ i, u i ≠ 0) (hx : ∀ i, x i ≠ 0)
    (hw : ∀ i, D.w v (x i) = D.w v (u i))
    (h : ∀ i, x i - u i = 0 ∨ D.w v (u i) < D.w v (x i - u i)) (d : I →₀ ℕ) :
    let U := d.prod fun i n => u i ^ n
    let X := d.prod fun i n => x i ^ n
    U ≠ 0 ∧ X ≠ 0 ∧ D.w v X = D.w v U ∧ (X - U = 0 ∨ D.w v U < D.w v (X - U)) :=
  D.sameLeading_prod (u := fun i => u i ^ d i) (x := fun i => x i ^ d i) d.support
    (fun i => D.sameLeading_pow ⟨hu i,hx i,hw i,h i⟩ _)

/-- Replacing all monomials at once, including those of larger weight.
A constant term contributes zero error. -/
theorem strict_polynomial (v : V) (u x : I → L) (hu : ∀ i, u i ≠ 0) (hx : ∀ i, x i ≠ 0)
    (hw : ∀ i, D.w v (x i) = D.w v (u i))
    (h : ∀ i, x i - u i = 0 ∨ D.w v (u i) < D.w v (x i - u i))
    (r : ℝ) (s : Finset (I →₀ ℕ)) (c : (I →₀ ℕ) → K)
    (hl : ∀ d ∈ s, r ≤ D.w v (d.prod fun i n => u i ^ n)) :
    let z := (∑ d ∈ s, c d • (d.prod fun i n => x i ^ n)) -
      ∑ d ∈ s, c d • (d.prod fun i n => u i ^ n)
    z = 0 ∨ r < D.w v z := by
  apply D.strict_smul_sub v r s c (fun d => d.prod fun i n => x i ^ n)
    (fun d => d.prod fun i n => u i ^ n)
  intro d hd
  exact (D.strict_monomial v u x hu hx hw h d).2.2.2.imp_right (lt_of_le_of_lt (hl d hd))

end Data
end Crossings.Gap
