module
public import Crossings.Finite.Tests
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Algebra.Field.Subfield.Basic

/-! Specialization of bounded-format tests in one complex ultrapower.
The choices of coefficients, parameters, exponents and witnesses may all
depend on the window. Only the pattern of the observed variables is frozen. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

variable {ι α : Type*} {d M : ℕ} {P : Finset Nat.Primes} {U : Ultrafilter ℕ}

theorem select_eventually {l : Filter ℕ} [l.NeBot] {p : ℕ → α → Prop}
    (h : ∀ᶠ n in l, ∃ x, p n x) : ∃ x : ℕ → α, ∀ᶠ n in l, p n (x n) := by
  obtain ⟨_,a,_⟩ := h.exists
  refine ⟨fun n => if z : ∃ x, p n x then z.choose else a, ?_⟩
  filter_upwards [h] with n hn
  simpa only [dite_eq_left hn] using hn.choose_spec

theorem freeze [Finite α] (x : ℕ → α) (U : Ultrafilter ℕ) :
    ∃ a, ∀ᶠ n in (U : Filter ℕ), x n = a :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨x n,rfl⟩)

abbrev Sky (U : Ultrafilter ℕ) := Germ (U : Filter ℕ) ℂ
abbrev up (U : Ultrafilter ℕ) : (ℕ → ℂ) →+* Sky U := Germ.coeRingHom _

theorem up_eq {x y : ℕ → ℂ} :
    up U x = up U y ↔ ∀ᶠ n in (U : Filter ℕ), x n = y n := Germ.coe_eq

theorem up_zero {x : ℕ → ℂ} :
    up U x = 0 ↔ ∀ᶠ n in (U : Filter ℕ), x n = 0 :=
  up_eq (y := 0)

theorem up_ne {x : ℕ → ℂ} :
    up U x ≠ 0 ↔ ∀ᶠ n in (U : Filter ℕ), x n ≠ 0 := by
  rw [Ne, up_zero]
  exact ⟨fun h => (not_eventually.mp h).eventually, fun h g => (h.and g).exists.elim
    (fun _ ht => ht.1 ht.2)⟩

theorem up_mul (x y : ℕ → ℂ) :
    up U (fun n => x n * y n) = up U x * up U y := rfl

theorem up_add (x y : ℕ → ℂ) :
    up U (fun n => x n + y n) = up U x + up U y := rfl

theorem up_sum {s : Finset α} (x : α → ℕ → ℂ) :
    up U (fun n => ∑ i ∈ s, x i n) = ∑ i ∈ s, up U (x i) := by
  rw [← map_sum]
  exact congrArg _ (funext fun n => (Finset.sum_apply n s x).symm)

theorem up_prod {s : Finset α} (x : α → ℕ → ℂ) :
    up U (fun n => ∏ i ∈ s, x i n) = ∏ i ∈ s, up U (x i) := by
  rw [← map_prod]
  exact congrArg _ (funext fun n => (Finset.prod_apply n s x).symm)

def Test.sa (T : Test d M P ι) (i : Fin M) : ℂ :=
  (T.c i : ℂ) * (∏ p : P, ((p.val.val : ℕ) : ℂ) ^ T.exp i p) * ∏ j, T.par i j

/-- For any fixed parameter field R, the following three conditions suffice
to carry the coefficients through the ultrafilter. -/
structure Allowed (U : Ultrafilter ℕ) (R : Subfield (Sky U)) (P : Finset Nat.Primes)
    (B : ℕ → Finset ℂ) (h : ℕ → ℝ) : Prop where
  coeff : ∀ c : ℕ → ℚ, (∀ᶠ n in (U : Filter ℕ), ratHeight (c n) ≤ h n) →
    up U (fun n => (c n : ℂ)) ∈ R
  primes : ∀ p ∈ P, ∀ e : ℕ → ℤ, up U (fun n => ((p.val : ℕ) : ℂ) ^ e n) ∈ R
  param : ∀ z : ℕ → ℂ, (∀ᶠ n in (U : Filter ℕ), z n = 1 ∨ z n ∈ B n) → up U z ∈ R

variable {R : Subfield (Sky U)} {B : ℕ → Finset ℂ} {h : ℕ → ℝ}

theorem Allowed.coefficient (a : Allowed U R P B h) (T : ℕ → Test d M P ι)
    (ht : ∀ᶠ n in (U : Filter ℕ), (T n).admits (B n) (h n)) (i : Fin M) :
    up U (fun n => (T n).sa i) ∈ R := by
  unfold Test.sa
  rw [up_mul,up_mul,up_prod,up_prod]
  exact R.mul_mem
    (R.mul_mem (a.coeff (fun n => (T n).c i) (ht.mono fun n hn => hn.1 i))
      (R.prod_mem fun p _ => a.primes p.val p.property (fun n => (T n).exp i p)))
    (R.prod_mem fun j _ => a.param (fun n => (T n).par i j) (ht.mono fun n hn => hn.2 i j))

open MvPolynomial

theorem Test.poly_lift [Finite ι] (a : Allowed U R P B h) (T : ℕ → Test d M P ι)
    (ht : ∀ᶠ n in (U : Filter ℕ), (T n).admits (B n) (h n)) :
    ∃ f : MvPolynomial ι R, ∀ Y : ℕ → ι → ℂ,
      aeval (fun i => up U (fun n => Y n i)) f = up U (fun n => (T n).value (Y n)) := by
  obtain ⟨v,hv⟩ := freeze (fun n => (T n).var) U
  let c := fun i => (⟨_, a.coefficient T ht i⟩ : R)
  let var : Fin M → Fin d → MvPolynomial ι R := fun i j => (v i j).elim 1 X
  refine ⟨∑ i, C (c i) * ∏ j, var i j, ?_⟩
  intro Y
  change _ = up U (fun n => ∑ i, (T n).sa i * ∏ j, ((T n).var i j).elim 1 (Y n))
  rw [map_sum,up_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [map_mul,aeval_C,map_prod,up_mul,up_prod]
  refine congrArg₂ (· * ·) rfl <| prod_congr rfl fun j _ => ?_
  have he : up U (fun n => ((T n).var i j).elim 1 (Y n)) =
      up U (fun n => (v i j).elim 1 (Y n)) := by
    apply up_eq.mpr
    filter_upwards [hv] with n hn
    rw [hn]
  rw [he]
  unfold var
  cases v i j with
  | none => exact map_one _
  | some i => exact aeval_X _ _

theorem Allowed.no_poly [Finite ι] (a : Allowed U R P B h) (T : ℕ → Test d M P ι)
    (ht : ∀ᶠ n in (U : Filter ℕ), (T n).admits (B n) (h n))
    {Y Z : ℕ → ι → ℂ}
    (ev : ∀ᶠ n in (U : Filter ℕ), (T n).value (Y n) = 0)
    (nz : ∀ᶠ n in (U : Filter ℕ), (T n).value (Z n) ≠ 0) :
    ¬ AlgebraicIndependent R (fun i => up U (fun n => Y n i)) := by
  obtain ⟨f,hf⟩ := Test.poly_lift a T ht
  intro ai
  have z : f = 0 := (algebraicIndependent_iff_injective_aeval.mp ai)
    (by rw [hf,up_zero.mpr ev,map_zero])
  apply up_ne.mpr nz
  rw [← hf,z,map_zero]

theorem bad_transfer [Finite ι] (U : Ultrafilter ℕ) (R : Subfield (Sky U))
    {B : ℕ → Finset ℂ} {h : ℕ → ℝ} {Y : ℕ → ι → ℂ}
    (coeff : ∀ c : ℕ → ℚ, (∀ᶠ n in (U : Filter ℕ), ratHeight (c n) ≤ h n) →
      up U (fun n => (c n : ℂ)) ∈ R)
    (primes : ∀ p ∈ P, ∀ e : ℕ → ℤ, up U (fun n => ((p.val : ℕ) : ℂ) ^ e n) ∈ R)
    (param : ∀ z : ℕ → ℂ, (∀ᶠ n in (U : Filter ℕ), z n = 1 ∨ z n ∈ B n) → up U z ∈ R)
    (bad : ∀ᶠ n in (U : Filter ℕ), Bad d M P (B n) (h n) (Y n)) :
    ¬ AlgebraicIndependent R (fun i => up U (fun n => Y n i)) := by
  obtain ⟨T,ht⟩ := select_eventually bad
  obtain ⟨Z,hz⟩ := select_eventually (ht.mono fun _ hn => hn.2.2)
  let a : Allowed U R P B h := ⟨coeff,primes,param⟩
  exact a.no_poly T (ht.mono fun _ hn => hn.1) (ht.mono fun _ hn => hn.2.1) hz

end Finite
end Crossings
