module

public import Collatz.Exchange.SparseMoment

/-!
# Separation on the compact range with the two finite places
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Collatz.Subspace

def first (D : ℕ) := D/3/2

def span (D : ℕ) := D/3-1-first D

variable {s r h e D b : ℕ} {p v α : ℝ} {x : Bits (2*D)}

lemma compact_paid (g : Range p v s r D h e) :
    σ r*s ≤ (first D:ℝ) + 2 := by
  have ht : (D:ℝ) ≤ 6*(first D:ℝ)+5 := by
    exact_mod_cast (by unfold first; omega : D ≤ 6*first D+5)
  linarith [g.low,g.scale,mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) D) g.bias.2.le]

lemma compact_length (g : Range p v s r D h e) :
    σ r*s ≤ ((depth e (first D+span D)-depth e (first D):ℕ):ℝ) := by
  have hd := g.large
  have ht : (D:ℝ) ≤ 8*((depth e (first D+span D)-depth e (first D):ℕ):ℝ) := by
    exact_mod_cast (by unfold span first depth; omega :
      D ≤ 8*(depth e (first D+span D)-depth e (first D)))
  linarith [g.low,g.scale,mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) D) g.bias.2.le]

lemma compact_height (g : Range p v s r D h e) (hα : 0 < α) (hp : α ≤ p)
    (hx : Admissible p D b x) :
    (height (b+h) x (first D):ℝ)+depth e (first D+span D) ≤ (10+6/α)*s := by
  have hm := (g.heights hx (show first D ≤ D by unfold first; omega)).2
  have hh : (depth e (first D+span D):ℝ) ≤ 6/α*s := by
    have ht : (depth e (first D+span D):ℝ) ≤ e+2*(D:ℝ) := by
      exact_mod_cast (by unfold depth span first; omega :
        depth e (first D+span D) ≤ e+2*D)
    rw [div_mul_eq_mul_div,le_div_iff₀ hα]
    linarith only [mul_le_mul_of_nonneg_left ht g.bias.1.le,
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (depth e (first D+span D))),
      g.inverse,g.high]
  linarith only [hh,hm,g.high]

def Distinct (α : ℝ) (r s : ℕ) :=
  ∀ p v : ℝ, α ≤ p → ∀ h e D b : ℕ, Range p v s r D h e →
    ∀ x : Bits (2*D), Admissible p D b x →
      Separated (RunCost.segment (grid (b+h) e x) (first D)) (span D) s v

/-- One threshold works at all positions and all counts in the compact range. -/
theorem compact_separation (ext : External.Schlickewei23)
    (hα : 0 < α) (r : ℕ) : ∀ᶠ s in atTop, Distinct α r s := by
  filter_upwards [linear_compact ext (σ_pos r) (10+6/α)] with s hs
  intro p v hp h e D b g x hx
  let f := fun j => first D + j
  have hf : Monotone f := fun _ _ hh => Nat.add_le_add_left hh _
  have hh := (g.heights hx (show first D ≤ D by unfold first; omega)).1
  exact hs v g.width 3 2 (Or.inr ⟨rfl,rfl⟩)
    (fun j => height (b+h) x (f j)) (fun j => depth e (f j))
    ((height_dec _ _).comp_monotone hf) ((depth_inc _).comp hf) (span D)
    (show σ r*s ≤ height (b+h) x (first D) by linarith only [g.scale,g.low,hh])
    (compact_length g) (compact_height g hα hp hx)

end

end Collatz.Exchange
