module

public import Collatz.Rees.DigitsBound

/-!
# Cutting a raw interval at an integer
-/

@[expose] public section

namespace Collatz.Rees

open Finset Function Fourier

noncomputable section

variable {I : Type*}

lemma union_bound (P : Sample I) (p q r : I → Prop)
    (h : ∀ i ∈ P.labels, p i → q i ∨ r i) : P.prob p ≤ P.prob q + P.prob r := by
  classical
  unfold Sample.prob
  rw [← Sample.mean_add]
  apply Sample.mean_mono
  intro i hi
  by_cases hp : p i
  · rcases h i hi hp with hq|hr
    · simp only [ite_eq_left hp,ite_eq_left hq]
      split <;> norm_num
    simp only [ite_eq_left hp,ite_eq_left hr]
    split <;> norm_num
  simp only [ite_eq_right hp]
  split_ifs <;> norm_num

/-- An upper bound can use closed pieces even at integral endpoints. -/
lemma cut {v u x : ℝ} {q z : ℤ} (hv : 0 ≤ v) (hv' : v < 1)
    (hu : u ≤ 1) (hx : 0 ≤ x) (hx' : x < 1)
    (h₁ : z+v ≤ q+x) (h₂ : q+x ≤ z+v+u) :
    (q = z ∧ v ≤ x ∧ x ≤ v+min u (1-v)) ∨
    (q = z+1 ∧ 0 ≤ x ∧ x ≤ u-min u (1-v)) := by
  have hl : z < q+1 := by exact_mod_cast (show (z:ℝ) < q+1 by linarith)
  have hr : q < z+2 := by exact_mod_cast (show (q:ℝ) < z+2 by linarith)
  by_cases he : q=z
  · subst q
    left
    rw [add_min]
    exact ⟨rfl,by linarith,le_min (by linarith) (by linarith)⟩
  have hh : q=z+1 := by omega
  right
  rw [hh,Int.cast_add,Int.cast_one] at h₂
  exact ⟨hh,hx,by linarith [min_le_right u (1-v)]⟩

lemma forward_back {G : Schedule} {s S : ℕ} {z : ℤ} (a h : ℕ) (ht : G.E s = S)
    (hc : (G.carry s:ℤ) = z) (he : G.Z s ≡ a [MOD M h]) :
    G.n s ≡ back a (N S*z.toNat) (M h) [MOD M h] := by
  rw [← hc,Int.toNat_natCast,← back_iff (M_pos _),← ht,← G.Z_lift]
  exact he

end

end Collatz.Rees
