module
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Tactic.Linarith

/-! The monomial separation argument of Theorem 4.1, in global coordinates.
A point of T represents a level of a single B-class outside the open set.
The coefficients are those of intercept differences from a common origin.
No assumption is made on cancellation at the moving threshold. -/
@[expose] public section
namespace Crossings
open Set TopologicalSpace

section
variable {T I K : Type*} [LinearOrder T]

/-- Product formula and the bounds on both sides of a cut. Other primes
can be summed because each individual contribution there is nonnegative. -/
theorem term_between {w₂ w₃ wr rest t r u : ℝ}
    (bal : w₂ + w₃ + wr + rest = 0) (h : 0 ≤ rest)
    (h₂ : t ≤ w₂) (hr : r ≤ wr) (h₃ : u ≤ w₃) :
    u ≤ w₃ ∧ (w₃ < -(t+r) ∨
      (w₃ = -(t+r) ∧ w₂ = t ∧ wr = r ∧ rest = 0)) := by
  refine ⟨h₃, ?_⟩
  by_cases lt : w₃ < -(t+r)
  · exact .inl lt
  · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The coefficients of s(t)-s(reference) on the monomial classes I.
The height coordinate is the negative three-adic valuation. -/
structure ClassExpansion (T I K : Type*) [LinearOrder T] where
  coeff : T → I → K
  tag : T → I
  weight : I → ℝ
  scarce : ∀ a b, {i | coeff a i ≠ coeff b i}.Finite
  bounds : ∀ a b, a < b → ∀ i, coeff a i ≠ coeff b i →
    (weight (tag a) < weight i ∨ i = tag a) ∧ weight i ≤ weight (tag b)

namespace ClassExpansion
variable (E : ClassExpansion T I K)

/-- Produce the support bounds from the three valuations and the product
formula for each monomial. A term with the same valuations as a slope
represents the very same class. -/
def ofPlaces (f : T → I → K) (x : T → I) (two three real rest : I → ℝ)
    (finite : ∀ a b, {i | f a i ≠ f b i}.Finite)
    (bal : ∀ i, two i + three i + real i + rest i = 0)
    (slope : ∀ a, rest (x a) = 0)
    (unique : ∀ a i, two i = two (x a) → real i = real (x a) → rest i = 0 → i = x a)
    (cut : ∀ a b, a < b → ∀ i, f a i ≠ f b i → 0 ≤ rest i ∧
      two (x a) ≤ two i ∧ real (x a) ≤ real i ∧ three (x b) ≤ three i) :
    ClassExpansion T I K where
  coeff := f
  tag := x
  weight i := -three i
  scarce := finite
  bounds a b h i ne := by
    obtain ⟨o, t, r, u⟩ := cut a b h i ne
    refine ⟨?_, neg_le_neg u⟩
    rcases (term_between (bal i) o t r u).2 with lt | ⟨_, ht, hr, ho⟩
    · left; linarith [bal (x a), slope a]
    · exact .inr (unique a i ht hr ho)

/-- In a triple of survivors the outer difference cannot be supported
on just the two slope classes. -/
def Survives : Prop := ∀ a b c : T, a < b → b < c →
  ∃ i, E.coeff a i ≠ E.coeff c i ∧ i ≠ E.tag a ∧ i ≠ E.tag c

def mask (l r a : T) : Set I :=
  {i | E.coeff l i ≠ E.coeff r i ∧ E.weight i ≤ E.weight (E.tag a)}

/-- A separating term persists in every larger interval. The non-strict
test at the right end is essential, even when two terms cancel. -/
theorem mask_ne (hs : E.Survives) {l a b c r : T} (hla : l ≤ a)
    (hab : a < b) (hbc : b < c) (hcr : c ≤ r) :
    E.mask l r a ≠ E.mask l r c := by
  obtain ⟨i, hi, ha, hc⟩ := hs a b c hab hbc
  obtain ⟨lo, up⟩ := E.bounds a c (hab.trans hbc) i hi
  have hlo := lo.resolve_right ha
  have left : E.coeff l i = E.coeff a i := by
    rcases hla.eq_or_lt with h | h
    · rw [h]
    by_contra ne
    exact (not_lt_of_ge (E.bounds l a h i ne).2) hlo
  have right : E.coeff c i = E.coeff r i := by
    rcases hcr.eq_or_lt with h | h
    · rw [h]
    by_contra ne
    exact (not_lt_of_ge up) ((E.bounds c r h i ne).1.resolve_right hc)
  have hm : i ∈ E.mask l r c := ⟨by rwa [left, ← right], up⟩
  intro he
  rw [← he] at hm
  exact (not_lt_of_ge hm.2) hlo

/-- For fixed endpoints only finitely many levels can survive, including
the endpoints and any exact ties. A mask occurs at most twice. -/
theorem finite_between (hs : E.Survives) (l r : T) : (Icc l r).Finite := by
  classical
  let first := fun a => ∃ b, l ≤ b ∧ b < a ∧ E.mask l r b = E.mask l r a
  let key := fun a => (E.mask l r a, decide (first a))
  have step (a c : T) (ha : l ≤ a) (hc : c ≤ r) (h : a < c)
      (e : key a = key c) : False := by
    have m : E.mask l r a = E.mask l r c := congrArg Prod.fst e
    have f : decide (first a) = decide (first c) := congrArg Prod.snd e
    have g : first c := ⟨a, ha, h, m⟩
    have j : first a := of_decide_eq_true (f.trans (decide_eq_true g))
    obtain ⟨b, hb, hba, mb⟩ := j
    exact E.mask_ne hs hb hba h hc (mb.trans m)
  have inj : InjOn key (Icc l r) := by
    intro a ha c hc e
    rcases lt_trichotomy a c with h|h|h
    · exact (step a c ha.1 hc.2 h e).elim
    · exact h
    · exact (step c a hc.1 ha.2 h e.symm).elim
  apply Set.Finite.of_finite_image _ inj
  apply (((E.scarce l r).powerset).prod (finite_univ : (univ : Set Bool).Finite)).subset
  rintro _ ⟨a, _, rfl⟩
  exact ⟨fun _ h => h.1, mem_univ _⟩

/-- No measurability condition on the individual surviving class is needed. -/
theorem countable [TopologicalSpace T] [OrderClosedTopology T] [SeparableSpace T]
    (hs : E.Survives) : Countable T := by
  obtain ⟨D, hd, dense, bot, top⟩ := exists_countable_dense_bot_top T
  have covered : (univ : Set T) ⊆ ⋃ l ∈ D, ⋃ r ∈ D, Icc l r := by
    intro x _
    obtain ⟨l, hl, le⟩ : ∃ l ∈ D, l ≤ x := by
      by_cases h : IsBot x
      · exact ⟨x, bot x h, le_rfl⟩
      obtain ⟨a, ha⟩ := not_forall.mp (show ¬∀ a, x ≤ a from h)
      obtain ⟨y, hy, hd'⟩ := dense.inter_open_nonempty (Iio x) isOpen_Iio
        ⟨a, lt_of_not_ge ha⟩
      exact ⟨y, hd', le_of_lt hy⟩
    obtain ⟨r, hr, ge⟩ : ∃ r ∈ D, x ≤ r := by
      by_cases h : IsTop x
      · exact ⟨x, top x h, le_rfl⟩
      obtain ⟨a, ha⟩ := not_forall.mp (show ¬∀ a, a ≤ x from h)
      obtain ⟨y, hy, hd'⟩ := dense.inter_open_nonempty (Ioi x) isOpen_Ioi
        ⟨a, lt_of_not_ge ha⟩
      exact ⟨y, hd', le_of_lt hy⟩
    exact mem_biUnion hl (mem_biUnion hr ⟨le, ge⟩)
  exact countable_univ_iff.mp ((hd.biUnion fun l _ =>
    hd.biUnion fun r _ => (E.finite_between hs l r).countable).mono covered)

end ClassExpansion
end
end Crossings
