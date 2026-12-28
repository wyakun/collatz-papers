module
public import Crossings.Arithmetic.Height
public import Crossings.Arithmetic.Limits
public import Mathlib.Algebra.Field.Subfield.Basic

/-! The scale fields K and L as actual subfields of the rational ultrapower. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real Set
open scoped Topology
variable {U : Ultrafilter ℕ}

abbrev heightSeq (f : ℕ → ℚ) (n : ℕ) := ratHeight (f n)

/-- Growth conditions used below are stable under addition of a bounded
constant and under passage to smaller nonnegative functions. -/
structure Growth (U : Ultrafilter ℕ) where
  ok : (ℕ → ℝ) → Prop
  const : ∀ c, ok (fun _ => c)
  add : ∀ {x y}, ok x → ok y → ok (fun i => x i + y i)
  lower : ∀ {x y}, ok y → (∀ᶠ i in (U : Filter ℕ), 0 ≤ x i ∧ x i ≤ y i) → ok x

namespace Growth
variable (p : Growth U)

def accepts (x : Q U) : Prop := p.ok (heightSeq (rep x))

theorem accepts_seq (f : ℕ → ℚ) : p.accepts (seq U f) ↔ p.ok (heightSeq f) := by
  constructor
  · intro h
    apply p.lower h
    filter_upwards [rep_seq U f] with n hn
    exact ⟨ht_nonneg _, by simp [heightSeq,hn]⟩
  · intro h
    apply p.lower h
    filter_upwards [rep_seq U f] with n hn
    exact ⟨ht_nonneg _, by simp [heightSeq,hn]⟩

def field : Subfield (Q U) where
  carrier := {x | p.accepts x}
  zero_mem' := (p.accepts_seq (fun _ => 0)).mpr (p.const _)
  one_mem' := (p.accepts_seq (fun _ => 1)).mpr (p.const _)
  neg_mem' := by
    intro x
    induction x using Germ.inductionOn with
    | _ f =>
      intro hf
      apply (p.accepts_seq (-f)).mpr
      rw [show heightSeq (-f) = heightSeq f from funext fun i => ht_neg (f i)]
      exact (p.accepts_seq f).mp hf
  inv_mem' := by
    intro x
    induction x using Germ.inductionOn with
    | _ f =>
      intro hf
      apply (p.accepts_seq f⁻¹).mpr
      rw [show heightSeq f⁻¹ = heightSeq f from funext fun i => ht_inv (f i)]
      exact (p.accepts_seq f).mp hf
  mul_mem' := by
    intro x y
    induction x, y using Germ.inductionOn₂ with
    | _ f g =>
      intro h k
      apply (p.accepts_seq (f*g)).mpr
      apply p.lower (p.add ((p.accepts_seq _).mp h) ((p.accepts_seq _).mp k))
      exact Eventually.of_forall fun i => ⟨ht_nonneg _,ht_mul _ _⟩
  add_mem' := by
    intro x y
    induction x, y using Germ.inductionOn₂ with
    | _ f g =>
      intro h k
      apply (p.accepts_seq (f+g)).mpr
      apply p.lower (p.add (p.add (p.const (log 2)) ((p.accepts_seq _).mp h))
        ((p.accepts_seq _).mp k))
      exact Eventually.of_forall fun i => ⟨ht_nonneg _,ht_add _ _⟩

theorem mem (f : ℕ → ℚ) : seq U f ∈ p.field ↔ p.ok (heightSeq f) :=
  p.accepts_seq f

end Growth

namespace Scale
variable (s : Scale U)

def big : Growth U where
  ok := s.Bdd
  const c := (s.rate_const c).bdd
  add := Bdd.add
  lower h e := h.mono (e.mono fun _ h => h.2)

def little : Growth U where
  ok x := s.Rate x 0
  const := s.rate_const
  add h g := by simpa only [add_zero] using h.add g
  lower h e := (s.rate_const 0).squeeze h e

/-- The rational sequences of logarithmic height O(H). -/
def L : Subfield (Q U) := s.big.field

/-- The small field viewed in the full rational ultrapower. -/
def small : Subfield (Q U) := s.little.field

theorem mem_L (f : ℕ → ℚ) : seq U f ∈ s.L ↔ s.Bdd (heightSeq f) :=
  s.big.mem f

theorem mem_small (f : ℕ → ℚ) : seq U f ∈ s.small ↔ s.Rate (heightSeq f) 0 :=
  s.little.mem f

theorem small_le : s.small ≤ s.L := fun x h => show s.Bdd (heightSeq (rep x)) from
  (show s.Rate (heightSeq (rep x)) 0 from h).bdd

/-- The field K as a subfield of L. -/
def K : Subfield s.L := s.small.comap s.L.subtype

def realiz (x : s.L) : ℕ → ℚ := rep x.val

@[simp] theorem seq_realiz (x : s.L) : seq U (s.realiz x) = x.val := seq_rep x.val

theorem realiz_eq {x : s.L} {f : ℕ → ℚ} (h : seq U f = x.val) : f =ᶠ[↑U] s.realiz x :=
  rep_eq h

theorem realiz_nz {x : s.L} (h : x ≠ 0) :
    ∀ᶠ n in (U : Filter ℕ), s.realiz x n ≠ 0 :=
  seq_nz.mp (by rw [s.seq_realiz]; exact fun e => h (Subtype.ext e))

theorem bdd (x : s.L) : s.Bdd (heightSeq (s.realiz x)) := x.property

def h (x : s.L) : ℝ := s.rate (heightSeq (s.realiz x))

theorem h_spec (x : s.L) : s.Rate (heightSeq (s.realiz x)) (s.h x) :=
  (s.bdd x).rate (Eventually.of_forall fun _ => ht_nonneg _)

theorem h_spec' {x : s.L} {f : ℕ → ℚ} (e : seq U f = x.val) :
    s.Rate (heightSeq f) (s.h x) :=
  (s.h_spec x).congr ((s.realiz_eq e).symm.mono fun _ e => congrArg ratHeight e)

theorem h_nonneg (x : s.L) : 0 ≤ s.h x :=
  (s.rate_const 0).le (s.h_spec x) (Eventually.of_forall fun _ => ht_nonneg _)

theorem mem_K (x : s.L) : x ∈ s.K ↔ s.h x = 0 := by
  constructor
  · intro g
    exact (show s.Rate (heightSeq (s.realiz x)) 0 from g).eq
  · intro g
    change s.Rate (heightSeq (s.realiz x)) 0
    rw [← g]
    exact s.h_spec x

theorem h_add (x y : s.L) : s.h (x+y) ≤ s.h x + s.h y := by
  have e := s.h_spec' (x := x+y) (f := fun n => s.realiz x n + s.realiz y n)
    (show seq U (s.realiz x) + seq U (s.realiz y) = _ by simp)
  have a := ((s.rate_const (log 2)).add (s.h_spec x)).add (s.h_spec y)
  rw [zero_add] at a
  exact e.le a (Eventually.of_forall fun _ => ht_add _ _)

theorem h_mul (x y : s.L) : s.h (x*y) ≤ s.h x + s.h y := by
  have e := s.h_spec' (x := x*y) (f := fun n => s.realiz x n * s.realiz y n)
    (show seq U (s.realiz x) * seq U (s.realiz y) = _ by simp)
  exact e.le ((s.h_spec x).add (s.h_spec y)) (Eventually.of_forall fun _ => ht_mul _ _)

@[simp] theorem h_inv (x : s.L) : s.h x⁻¹ = s.h x := by
  have e := s.h_spec' (x := x⁻¹) (f := fun n => (s.realiz x n)⁻¹)
    (show (seq U (s.realiz x))⁻¹ = _ by simp)
  rw [show heightSeq (fun n => (s.realiz x n)⁻¹) = heightSeq (s.realiz x) from
    funext fun i => ht_inv _] at e
  exact e.eq.symm

end Scale
end Crossings.Arithmetic
