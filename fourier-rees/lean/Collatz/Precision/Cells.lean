module

public import Collatz.Precision.JointWindow

/-!
# The support restriction at a fixed total

A simultaneous lower bound on the half-open cells requires at least
as many different words as cells. This is independent of any estimates
on their Fourier coefficients.
-/

@[expose] public section

namespace Collatz.Precision.Limits

open Finset Rees Matching GapLaw Fourier JointWindow Classical

noncomputable section

def cell (q i : ℕ) (x : ℝ) : Prop := i ≤ x * N q ∧ x * N q < i+1

variable {s n h p q : ℕ}

theorem cell_count (hs : 0 < s) (side : Side)
    (hc : ∀ a < M h, ∀ b < N p, ∀ i < N q,
      0 < prob hs (.fixed n) (test s h p a b side (cell q i))) :
    K h p * N q ≤ (s+n-1).choose (s-1) := by
  let code (W : Word) : ℕ × ℕ × ℕ :=
    let G := schedule (s+n) W
    (G.n s % M h, G.u s % N p, ⌊side.coordinate G s * N q⌋₊)
  let A := range (M h) ×ˢ (range (N p) ×ˢ range (N q))
  have hsub : A ⊆ (words s (s+n)).image code := by
    rintro ⟨a,b,i⟩ hi
    simp only [A,mem_product,mem_range] at hi
    have ht := hc a hi.1 b hi.2.1 i hi.2.2
    rw [fixed_prob,value,Sample.prob,Sample.mean] at ht
    by_contra he
    refine (ne_of_gt ht) (sum_eq_zero fun W hw => ?_)
    rw [ite_eq_right,mul_zero]
    intro htest
    apply he
    refine mem_image.mpr ⟨W,hw,?_⟩
    obtain ⟨⟨ha,hb⟩,hx,hy⟩ := htest
    have h1 : (schedule (s+n) W).n s % M h = a := Eq.trans ha (Nat.mod_eq_of_lt hi.1)
    have h2 : (schedule (s+n) W).u s % N p = b := Eq.trans hb (Nat.mod_eq_of_lt hi.2.1)
    have h3 : ⌊side.coordinate (schedule (s+n) W) s * N q⌋₊ = i :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) hx)).mpr ⟨hx,hy⟩
    simp only [code,h1,h2,h3]
  have hl := (card_le_card hsub).trans card_image_le
  simp only [A,card_product,card_range,← mul_assoc] at hl
  cases s with
  | zero => omega
  | succ s =>
    rw [Nat.succ_add,cardinal] at hl
    simpa only [K,Nat.succ_add,Nat.add_sub_cancel,Nat.succ_sub_one] using hl

end

end Collatz.Precision.Limits
