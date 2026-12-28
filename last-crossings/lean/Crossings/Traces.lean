module
public import Crossings.Euler
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Int.Interval

/-! Finite-dimensionality in Lemma 3.2. The prescribed local data are the
supports of the branch expansions at zero and infinity. We derive a single
finite Laurent box for all derivatives of each element, in all directions.
We work on the invariant vector space of integral elements R₀. -/
@[expose] public section
noncomputable section
namespace Crossings
open Set Function
variable {ι J σ K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] [Fintype J] [Fintype σ]

/-- The global coefficients are the coefficients of Tr(y^j x) as a Laurent
polynomial, indexed by j and its full exponent vector. At each place the
Bool selects zero or infinity, and σ indexes the conjugates. The support
condition is one implication, allowing cancellations in the local sum. -/
structure TraceData (D : ι → V →ₗ[K] V) (J σ : Type*) where
  trace : V →ₗ[K] (J → (ι → ℤ) → K)
  faithful : Injective trace
  powers : J → V
  occurs : ι → Bool → σ → V → ℚ → Prop
  bounded : ∀ h e s x, ∃ m : ℕ, ∀ r, occurs h e s x r → -(m:ℚ) ≤ r
  derivative : ∀ i h e s x r, occurs h e s (D i x) r → occurs h e s x r
  product : ∀ x j a, trace x j a ≠ 0 → ∀ h e, ∃ s p q,
    occurs h e s (powers j) p ∧ occurs h e s x q ∧
    p + q = if e then (a h : ℚ) else -(a h : ℚ)

namespace TraceData
variable {D : ι → V →ₗ[K] V} (d : TraceData D J σ)

omit [Fintype J] in
/-- A common lower bound over a finite family, all variables, conjugates
and both ends. A zero branch imposes no constraint. -/
theorem uniform_order {A : Type*} [Finite A] (f : A → V) :
    ∃ M : ℕ, ∀ a h e s r, d.occurs h e s (f a) r → -(M:ℚ) ≤ r := by
  choose m hm using d.bounded
  let g := fun u : A × ι × Bool × σ => m u.2.1 u.2.2.1 u.2.2.2 (f u.1)
  obtain ⟨M,hM⟩ := (finite_range g).bddAbove
  refine ⟨M, fun a h e s r hr => le_trans ?_ (hm h e s _ r hr)⟩
  have t : m h e s (f a) ≤ M := hM (mem_range_self (f := g) (a,h,e,s))
  exact neg_le_neg (by exact_mod_cast t)

/-- Every trace of every iterate stays within a fixed two-sided exponent
box. The bound is independent of both the order and the direction. -/
theorem exponents (x : V) :
    ∃ M : ℕ, ∀ (i : ι) (n : ℕ) (j : J) (a : ι → ℤ),
      d.trace ((D i)^[n] x) j a ≠ 0 → ∀ h, -(M:ℤ) ≤ a h ∧ a h ≤ M := by
  obtain ⟨b,hb⟩ := d.uniform_order d.powers
  obtain ⟨c,hc⟩ := d.uniform_order (fun _ : Unit => x)
  refine ⟨b+c,?_⟩
  intro i n j a ha h
  have down (n : ℕ) (e : Bool) (s : σ) (q : ℚ)
      (hq : d.occurs h e s ((D i)^[n] x) q) : d.occurs h e s x q := by
    induction n with
    | zero => exact hq
    | succ n ih =>
      rw [iterate_succ_apply'] at hq
      exact ih (d.derivative i h e s _ _ hq)
  have estimate (e : Bool) :
      -((b:ℚ) + c) ≤ if e then (a h : ℚ) else -(a h : ℚ) := by
    obtain ⟨s,p,q,hp,hq,id⟩ := d.product _ _ _ ha h e
    rw [← id]
    linarith [hb j h e s p hp,hc () h e s q (down n e s q hq)]
  have l : -((b:ℚ)+c) ≤ (a h : ℚ) := estimate true
  have u : (a h : ℚ) ≤ (b:ℚ)+c := neg_le_neg_iff.mp (estimate false)
  exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩

/-- Construct the trace space as the range of extension by zero from
the finite box. This establishes the box hypothesis of recover_from_boxes. -/
theorem trace_space (x : V) :
    ∃ U : Submodule K (J → (ι → ℤ) → K), FiniteDimensional K U ∧
       ∀ i n, d.trace ((D i)^[n] x) ∈ U := by
  classical
  obtain ⟨M,hm⟩ := d.exponents x
  let B := {a : ι → ℤ | ∀ h, -(M:ℤ) ≤ a h ∧ a h ≤ M}
  let f : B → (ι → Icc (-(M:ℤ)) (M:ℤ)) := fun a h => ⟨a.val h,a.property h⟩
  have finj : Injective f := by
    intro a b e
    exact Subtype.ext (funext fun h => congrArg Subtype.val (congrFun e h))
  have : Finite B := Finite.of_injective f finj
  let extend : (J → B → K) →ₗ[K] (J → (ι → ℤ) → K) :=
    { toFun := fun y j a => if h : a ∈ B then y j ⟨a,h⟩ else 0
      map_add' := by intro y z; funext j a; by_cases h : a ∈ B <;> simp [h]
      map_smul' := by intro r y; funext j a; by_cases h : a ∈ B <;> simp [h] }
  refine ⟨LinearMap.range extend, inferInstance, ?_⟩
  intro i n
  refine ⟨fun j a => d.trace ((D i)^[n] x) j a.val, ?_⟩
  funext j a
  by_cases h : a ∈ B
  · simp [extend,h]
  · have z : d.trace ((D i)^[n] x) j a = 0 := by
      by_contra ne
      exact h (hm i n j a ne)
    simp [extend,h,z]

include d in
/-- Lemma 3.2, from the local branch data to descent. There is no
finite-dimensionality hypothesis on any space of iterates. -/
theorem recover [CharZero K] [AddCommGroup W] [Module K W]
    (E : ∀ i, Expansion (D i) W)
    (comm : ∀ i j x, D i (D j x) = D j (D i x))
    (B : Submodule K V)
    (descent : ∀ x, (∀ i, ∃ r : ℚ, D i x = (r:K) • x) → x ∈ B) :
    ∀ x : V, x ∈ B := by
  have sub := recover_from_boxes D E comm ⊤ B (fun _ _ _ => Submodule.mem_top)
    d.trace d.faithful (fun i x _ => by
      obtain ⟨U,fin,h⟩ := d.trace_space x
      exact ⟨U,fin,h i⟩) (fun x _ => descent x)
  exact fun x => sub Submodule.mem_top

end TraceData
end Crossings
