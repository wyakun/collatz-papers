module

public import Collatz.Rees.Characters

/-!
# Successful exchanges for a raw character

A frequency with a small multiple is tested using the enlarged
target Y. Subtracting the two exact character translations leaves
only the true change of W, whose absolute value is strictly bounded.
-/

@[expose] public section

namespace Collatz.Rees

def Away (x δ : ℝ) : Prop := ∀ j : ℤ, δ < |x-j|

lemma away_transfer {φ x y t δ : ℝ} {r z : ℤ}
    (hr : 0 < r) (he : r*φ = -x + t*y + z)
    (ht : |t| ≤ δ) (hy : |y| ≤ 1/2)
    (hw : Away x δ) : Away φ (δ / (2*r)) := by
  have hb : |t*y| ≤ δ * (1/2) := by
    rw [abs_mul]
    exact mul_le_mul ht hy (abs_nonneg _) ((abs_nonneg _).trans ht)
  intro j
  have h := hw (z-r*j)
  have e : x - ((z-r*j:ℤ):ℝ) = t*y - r*(φ-j) := by
    rw [Int.cast_sub,Int.cast_mul]
    linarith only [he]
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [e] at h
  have ha := h.trans_le (abs_sub _ _)
  rw [abs_mul (r:ℝ),abs_of_pos hr'] at ha
  rw [div_lt_iff₀ (by positivity)]
  linarith only [ha,hb]

namespace Schedule

variable {F G : Schedule} {s i : ℕ}

lemma Swap.W_ratio (e : Swap F G s i) : |((G.W s:ℝ)-F.W s)/M s| < 1/2 := by
  have hm := M_real s
  rw [abs_div,abs_of_pos hm,div_lt_iff₀ hm]
  have h := Int.cast_lt (R := ℝ) |>.mpr e.bound_W
  rw [Int.cast_mul,Int.cast_abs,Int.cast_sub,Int.cast_natCast,
    Int.cast_natCast,Int.cast_natCast,Int.cast_ofNat] at h
  linarith only [h]

theorem Swap.translate (e : Swap F G s i) (h p a b : ℕ) (r d : ℤ)
    (hr : ∃ k : ℤ, r * frequency (F.E s) s h p a b = (d:ℝ)/K h p + k) :
    ∃ z : ℤ, r * (G.phase s h p a b - F.phase s h p a b) =
      -(d * (G.Y s h p - F.Y s h p)) + (d:ℝ)/K h p * (((G.W s:ℝ)-F.W s)/M s) + z := by
  obtain ⟨z₁,h₁⟩ := F.translate s h p a b r d hr
  obtain ⟨z₂,h₂⟩ := G.translate s h p a b r d (by rw [e.length]; exact hr)
  refine ⟨z₂-z₁,?_⟩
  rw [mul_sub,h₁,h₂,Int.cast_sub]
  ring

/-- The deterministic implication behind the comparison of large
orders with the positive count of successful exchanges. -/
theorem Swap.success (e : Swap F G s i) (h p a b : ℕ) {r d : ℤ} {δ : ℝ}
    (hr : 0 < r)
    (ht : ∃ k : ℤ, r * frequency (F.E s) s h p a b = (d:ℝ)/K h p + k)
    (hd : |(d:ℝ)/K h p| ≤ δ)
    (hw : Away (d * (G.Y s h p - F.Y s h p)) δ) :
    Away (G.phase s h p a b - F.phase s h p a b) (δ / (2*r)) := by
  obtain ⟨_,he⟩ := e.translate h p a b r d ht
  exact away_transfer hr he hd e.W_ratio.le hw

end Schedule

end Collatz.Rees
