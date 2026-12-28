module
public import Crossings.Profiles
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Geometry of finite shortcut trajectories, §4. All levels are in
natural logarithms. Dates, lengths and even counts are divided by one
common scale, without a change of logarithm base. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory
open scoped Topology

def ht (x i : ℕ) : ℝ := Real.log ((step^[i] x : ℝ) + 1)

def last (x J : ℕ) (a : ℝ) : ℕ :=
  let F := (Finset.range (J+1)).filter (fun i => ht x i ≤ a)
  if h : F.Nonempty then F.max' h else 0

def even (x i : ℕ) : ℕ := i - ones (word i x)

abbrev Lim (U : Ultrafilter ℕ) (H : ℕ → ℝ) (i : ℕ → ℕ) (t : ℝ) : Prop :=
  Tendsto (fun n => (i n : ℝ) / H n) (U : Filter ℕ) (𝓝 t)

structure Window (U : Ultrafilter ℕ) (H : ℕ → ℝ) (J x : ℕ → ℕ) where
  cofinal : (U : Filter ℕ) ≤ atTop
  grow : Tendsto H U atTop
  pos : ∀ᶠ n in (U : Filter ℕ), 0 < x n
  T : ℝ
  duration : Lim U H J T
  p₀ : ℝ
  initial : Tendsto (fun n => ht (x n) 0 / H n) U (𝓝 p₀)

abbrev Segment := ℝ × ℝ
abbrev Family := List Segment

/-- A time packing in increasing order, allowing endpoints in common. -/
def Packed (C : ℝ → ℝ → Prop) (a b : ℝ) : Family → Prop
  | [] => a ≤ b
  | (l,r)::L => a ≤ l ∧ l ≤ r ∧ C l r ∧ Packed C r b L

def weight (w : ℝ → ℝ → ℝ) (L : Family) : ℝ :=
  (L.map fun i => w i.1 i.2).sum

def len (L : Family) : ℝ := weight (fun l r => r-l) L

def covered (L : Family) : Set ℝ := ⋃ i ∈ L, Ioo i.1 i.2

def low (p : ℝ → ℝ) (l r : ℝ) : ℝ := sInf (p '' Icc l r)

def gaps (p : ℝ → ℝ) (a b : ℝ) : Family → ℝ
  | [] => p b - low p a b
  | (l,r)::L => (p l - low p a l) + gaps p r b L

/-- Proposition 4.3 after dropping the nonnegative terminal valuation.
The function z supplies the initial cost at a, normally p a. -/
def Budget (p : ℝ → ℝ) (T : ℝ) (C : ℝ → ℝ → Prop) (z : ℝ → ℝ) : Prop :=
  ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T → 0 < low p a b →
    ∀ L, Packed C a b L → Real.log 2 * len L ≤ z a + gaps p a b L

abbrev Event := ∀ k : ℕ, (Fin k → ℝ) → Prop
def IsFσ {α : Type*} [TopologicalSpace α] (s : Set α) : Prop :=
  ∃ D : ℕ → Set α, (∀ n, IsClosed (D n)) ∧ s = ⋃ n, D n

def BadFsigma (P : Event) (T : ℝ) : Prop :=
  ∀ k, IsFσ {v : Fin k → ℝ | (∀ i, v i ∈ Icc 0 T) ∧ ¬ P k v}

/-- Countably many measurable classes, allowing arbitrary measurable
subsets of the classes and allowing repetitions. -/
def ClassCover (C : ℝ → ℝ → Prop) (E : Set ℝ) : Prop :=
  ∃ D : ℕ → Set ℝ, E ⊆ ⋃ n, D n ∧ (∀ n, MeasurableSet (D n)) ∧
    ∀ n, ∀ l ∈ D n, ∀ r ∈ D n, C l r

structure EventData (T : ℝ) (C : ℝ → ℝ → Prop) (P : Event) : Prop where
  empty : ∀ v, P 0 v
  bad : BadFsigma P T
  exc : ∀ (k : ℕ) (v : Fin k → ℝ), (∀ i, v i ∈ Icc 0 T) → P k v →
      ClassCover C {t ∈ Icc 0 T | ¬ P (k+1) (Fin.cons t v)}

namespace Window
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)

def date (_ : Window U H J x) (t : ℝ) (n : ℕ) : ℕ := min (J n) ⌊t * H n⌋₊

def p (t : ℝ) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => ht (x n) (W.date t n) / H n)

def h₀ : ℝ := low W.p 0 W.T
def θ : ℝ := W.p W.T
def band : Set ℝ := Ioo W.h₀ W.θ

def I (_ : Window U H J x) (h : ℝ) (n : ℕ) : ℕ := last (x n) (J n) (h * H n)

def q (h : ℝ) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => (W.I h n : ℝ) / H n)

def e (c d : ℝ) : ℝ :=
  limUnder (U : Filter ℕ)
    (fun n => ((even (x n) (W.I d n) : ℝ) - even (x n) (W.I c n)) / H n)

def removed (S : ℝ → ℝ → Prop) : Set ℝ :=
  {h | ∃ c d, c ∈ W.band ∧ d ∈ W.band ∧ h ∈ Ioo c d ∧ S c d}

def G (S : ℝ → ℝ → Prop) : Set ℝ :=
  {h ∈ W.band | h ∉ W.removed S ∧ ContinuousAt W.q h}

def cap (S : ℝ → ℝ → Prop) (a b : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ L : Family, Packed
    (fun c d => Icc c d ⊆ W.removed S ∩ Ioo a b) a b L ∧ r = weight W.e L}

end Window
end Crossings.Geometry
