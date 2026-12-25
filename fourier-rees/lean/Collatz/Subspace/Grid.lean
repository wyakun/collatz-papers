module

public import Collatz.Subspace.External
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Integer numerators and carries for the separation lemma

The representative is taken in (−A/2,A/2]. At a cut the numerator
x is congruent to k times the inverse of C modulo A. No choice of
a p-adic lift enters the computation of the carry.
-/

@[expose] public section

namespace Collatz.Subspace

def centered (A t : ℤ) := if 2*(t%A) ≤ A then t%A else t%A-A

def numerator (A C k : ℤ) := centered A (k * Int.gcdB A C)

lemma centered_bounds {A : ℤ} (ha : 0 < A) (t : ℤ) :
    -A < 2*centered A t ∧ 2*centered A t ≤ A := by
  have h₁ := Int.emod_nonneg t ha.ne'
  have h₂ := Int.emod_lt_of_pos t ha
  unfold centered
  split <;> omega

lemma centered_mod (A t : ℤ) : centered A t ≡ t [ZMOD A] := by
  unfold centered
  split
  · exact Int.mod_modEq _ _
  apply Int.modEq_of_dvd
  exact ⟨t/A + 1,by rw [Int.emod_def]; ring⟩

theorem numerator_mod {A C : ℤ} (h : Opposite A C) (k : ℤ) :
    C * numerator A C k ≡ k [ZMOD A] := by
  apply ((centered_mod _ _).mul_left C).trans
  have hh := Int.gcd_eq_gcd_ab A C
  rw [h.coprime,Nat.cast_one] at hh
  apply Int.modEq_of_dvd
  exact ⟨k * Int.gcdA A C,by linarith only [congrArg (fun z => k*z) hh]⟩

lemma numerator_spread {A C : ℤ} (h : Opposite A C) (k k' : ℤ) :
    |numerator A C k - numerator A C k'| < A := by
  unfold numerator
  have h₁ := centered_bounds h.pos.1 (k * Int.gcdB A C)
  have h₂ := centered_bounds h.pos.1 (k' * Int.gcdB A C)
  rw [abs_eq_max_neg]
  omega

structure Grid where
  A : ℕ → ℤ
  C : ℕ → ℤ
  gain : ℕ → ℤ
  powers : ∀ i j, Opposite (A i) (C j)
  dec : ∀ j, A (j+1) ∣ A j
  inc : ∀ j, C (j+1) = C j * gain j
  pos : ∀ j, 0 < gain j

namespace Grid

def ofPowers (b c : ℤ) (h : b = 2 ∧ c = 3 ∨ b = 3 ∧ c = 2)
    (M E : ℕ → ℕ) (hm : Antitone M) (he : Monotone E) : Grid where
  A j := b^(M j)
  C j := c^(E j)
  gain j := c^(E (j+1)-E j)
  powers i j := by
    refine ⟨M i,E j,?_⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  dec j := pow_dvd_pow _ (hm (Nat.le_succ j))
  inc j := by rw [← pow_add,Nat.add_sub_of_le (he (Nat.le_succ j))]
  pos j := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> positivity

variable (g : Grid)

def num (k : ℤ) (j : ℕ) := numerator (g.A j) (g.C j) k

def carry (k : ℤ) (j : ℕ) :=
  (g.gain j * g.num k (j+1) - g.num k j) / g.A (j+1)

theorem carry_eq (k : ℤ) (j : ℕ) :
    g.A (j+1)*g.carry k j = g.gain j * g.num k (j+1) - g.num k j := by
  apply Int.mul_ediv_cancel'
  have h₁ := (numerator_mod (g.powers j j) k).of_dvd (g.dec j)
  have h₂ := numerator_mod (g.powers (j+1) (j+1)) k
  have ht : g.C j * g.num k j ≡ g.C (j+1) * g.num k (j+1) [ZMOD g.A (j+1)] :=
    h₁.trans h₂.symm
  rw [g.inc j,mul_assoc] at ht
  have hd := ht.dvd
  rw [← mul_sub] at hd
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hd (g.powers (j+1) j).coprime

end Grid

end Collatz.Subspace
