module
public import Crossings.Finite.Tests
public import Crossings.Geometry.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Finset

/-! Finite observations, movement rules and the ordered tuple counts of §1.
All coefficient heights are natural logarithms, all public level and
date tolerances in this file use bits and integer steps. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {k : ℕ}

def px (x i : ℕ) : ℚ := 2^i / 3^ones (word i x)
def ps (x i : ℕ) : ℚ := px x i * step^[i] x - x

structure Point where
  n : ℕ
  s : ℚ
  x : ℚ

def shortcut (x i : ℕ) : Point := ⟨step^[i] x, ps x i, px x i⟩

def states (Y : Fin k → Point) : Fin k → ℂ := fun i => ((Y i).n : ℂ)

/-- The translation coordinates precede the slopes as in §4. -/
def pairs (Y : Fin k → Point) : Fin k ⊕ Fin k → ℂ :=
  Sum.elim (fun i => ((Y i).s : ℂ)) (fun i => ((Y i).x : ℂ))

structure Format where
  d : ℕ
  M : ℕ
  P : Finset Nat.Primes

def Pass (C : Format) (B : Finset ℂ) (c : ℝ) (Y : Fin k → Point) : Prop :=
  ¬ Bad C.d C.M C.P B c (states Y) ∧ ¬ Bad C.d C.M ∅ B c (pairs Y)

theorem Pass.mono {C : Format} {B B' : Finset ℂ} {c c' : ℝ} {Y : Fin k → Point}
    (h : Pass C B c Y) (s : B' ⊆ B) (le : c' ≤ c) : Pass C B' c' Y :=
  ⟨fun h' => h.1 (h'.mono s le), fun h' => h.2 (h'.mono s le)⟩

def Moves (N : ℕ) (h : ℝ) (i j : ℕ) : Prop := j < N ∧ |(j:ℝ)-i| ≤ h

def hits (x N : ℕ) (a : ℝ) : ℕ := last x N (a * Real.log 2)

/-- Date j is allowed after bracketing and then moving, in that order. -/
def Reaches (x N : ℕ) (h : ℝ) (m j : ℕ) : Prop :=
  ∃ i, hits x N (m-h) ≤ i ∧ i ≤ hits x N (m+h) ∧ Moves N h i j

/-- The stronger convention keeps the moved dates distinct as well.
There are no restrictions on the choices of j in the premise.
The universal quantifier on c implements the minimum over the k budgets. -/
def Robust (C : Format) (B : Finset ℂ) (X : ℕ → Point) (R : ℕ → ℕ → Prop)
    (h : ℕ → ℝ) (v : Fin k → ℕ) : Prop :=
  Injective v ∧ ∀ j : Fin k → ℕ, (∀ i, R (v i) (j i)) →
    Injective j ∧ ∀ c, (∀ i, c ≤ h (v i)) → Pass C B c (X ∘ j)

def Dates (C : Format) (B : Finset ℂ) (X : ℕ → Point) (N : ℕ) (h : ℕ → ℝ)
    (v : Fin k → ℕ) : Prop :=
  Robust C B X (fun i => Moves N (h i) i) h v

def Levels (C : Format) (B : Finset ℂ) (x N : ℕ) (a b β : ℝ)
    (v : Fin k → ℕ) : Prop :=
  (∀ i, a < v i - β*N ∧ v i + β*N < b) ∧
  Robust C B (shortcut x) (Reaches x N (β*N)) (fun _ => β*N) v

def Exact (C : Format) (B : Finset ℂ) (x N : ℕ) (β : ℝ) (v : Fin k → ℕ) : Prop :=
  let j := fun i => hits x N (v i)
  Injective v ∧ Injective j ∧ ¬ Bad C.d C.M C.P B (β*N) (states (shortcut x ∘ j))

def levels (a b : ℝ) : Finset ℕ :=
  (Finset.range ⌈b⌉₊).filter (fun m => a < (m:ℝ))

@[simp] theorem mem_levels {m : ℕ} {a b : ℝ} :
    m ∈ levels a b ↔ a < (m:ℝ) ∧ (m:ℝ) < b := by
  simp [levels, Nat.lt_ceil, and_comm]

def tuples (k : ℕ) (D : Finset ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => D

@[simp] theorem mem_tuples {v : Fin k → ℕ} {D : Finset ℕ} :
    v ∈ tuples k D ↔ ∀ i, v i ∈ D := by simp [tuples]

@[simp] theorem card_tuples (k : ℕ) (D : Finset ℕ) :
    (tuples k D).card = D.card ^ k := by simp [tuples,Fintype.card_piFinset]

def number (k : ℕ) (D : Finset ℕ) (P : (Fin k → ℕ) → Prop) : ℕ :=
  ((tuples k D).filter P).card

theorem number_le (k : ℕ) (D : Finset ℕ) (P : (Fin k → ℕ) → Prop) :
    number k D P ≤ D.card ^ k :=
  (Finset.card_filter_le _ _).trans (card_tuples k D).le

theorem number_mono {D : Finset ℕ} {P Q : (Fin k → ℕ) → Prop}
    (h : ∀ v, (∀ i, v i ∈ D) → P v → Q v) :
    number k D P ≤ number k D Q := by
  apply Finset.card_le_card
  intro v hv
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨a,h v (mem_tuples.mp a) b⟩

def levelCount (k : ℕ) (C : Format) (B : Finset ℂ) (x N : ℕ) (a b β : ℝ) : ℕ :=
  number k (levels a b) (Levels C B x N a b β)

def exactCount (k : ℕ) (C : Format) (B : Finset ℂ) (x N : ℕ) (a b β : ℝ) : ℕ :=
  number k (levels a b) (Exact C B x N β)

def dateCount (k : ℕ) (C : Format) (B : Finset ℂ) (x N : ℕ) (β : ℝ) : ℕ :=
  number k (Finset.range N) (Dates C B (shortcut x) N (fun _ => β*N))

def scaledCount (k : ℕ) (C : Format) (B : Finset ℂ) (X : ℕ → Point)
    (N : ℕ) (D : Finset ℕ) (β : ℝ) : ℕ :=
  number k D (Dates C B X N (fun i => β * bits (X i).n))

def bitMin (x N : ℕ) : ℝ := sInf ((fun i => bits (step^[i] x)) '' Set.Icc 0 N)

def Band (x N : ℕ) (a b : ℝ) : Prop :=
  bitMin x N ≤ a ∧ a < b ∧ b ≤ bits (step^[N] x)

end Finite
end Crossings
