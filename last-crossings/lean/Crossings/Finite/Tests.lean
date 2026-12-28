module
public import Crossings.Normalization
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-! Finite polynomial tests of Section 1. Padding by zero coefficients,
unit parameter factors and absent variables encodes all smaller formats.
The nonzero condition comes after specialization of the parameters. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function
open scoped Classical
variable {ι : Type*} {d M : ℕ} {P : Finset Nat.Primes}

/-- Variable occurrences and parameter occurrences are recorded separately,
so each of the two total degrees has its own cap. -/
structure Test (d M : ℕ) (P : Finset Nat.Primes) (ι : Type*) where
  c : Fin M → ℚ
  exp : Fin M → P → ℤ
  par : Fin M → Fin d → ℂ
  var : Fin M → Fin d → Option ι

def Test.admits (T : Test d M P ι) (B : Finset ℂ) (h : ℝ) : Prop :=
  (∀ i, ratHeight (T.c i) ≤ h) ∧
    ∀ i j, T.par i j = 1 ∨ T.par i j ∈ B

def Test.value (T : Test d M P ι) (Y : ι → ℂ) : ℂ :=
  ∑ i, (T.c i : ℂ) * (∏ p : P, ((p.val.val : ℕ) : ℂ) ^ T.exp i p) *
    (∏ j, T.par i j) * ∏ j, (T.var i j).elim 1 Y

/-- The witnessing polynomial is not the zero function after specialization.
This is equivalent to being nonzero as a polynomial over the infinite field ℂ. -/
def Bad (d M : ℕ) (P : Finset Nat.Primes) (B : Finset ℂ) (h : ℝ)
    (Y : ι → ℂ) : Prop :=
  ∃ T : Test d M P ι, T.admits B h ∧ T.value Y = 0 ∧ ∃ Z, T.value Z ≠ 0

theorem Bad.mono {B B' : Finset ℂ} {h h' : ℝ} {Y : ι → ℂ}
    (bad : Bad d M P B h Y) (sub : B ⊆ B') (le : h ≤ h') :
    Bad d M P B' h' Y := by
  obtain ⟨T,⟨hc,hb⟩,ev,nz⟩ := bad
  exact ⟨T,⟨fun i => (hc i).trans le,fun i j => (hb i j).imp_right (fun h => sub h)⟩,ev,nz⟩

end Finite
end Crossings
