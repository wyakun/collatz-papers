module

public import Collatz.Rees.Orders
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Nonintegral changes for characters of bounded order

A binary denominator survives a change by an odd U. A ternary
one survives a change by a V coprime to three. Neither can be
cancelled by the other coordinate.
-/

@[expose] public section

namespace Collatz.Rees.Schedule

variable {F G : Schedule} {s i : ℕ}

lemma Swap.whole_iff (e : Swap F G s i) (h p a b : ℕ) :
    Whole (G.phase s h p a b - F.phase s h p a b) ↔
      (M h:ℤ) ∣ a*(N (F.E i) * deltaZ (i+1) (G.L s i)) ∧
      (N p:ℤ) ∣ b*(M (s-(i+1)) * deltaW (i+1) (G.L s i)) := by
  rw [← e.change_Z,← e.change_W]
  have he : G.phase s h p a b - F.phase s h p a b =
      ((↑((a:ℤ)*((G.Z s:ℤ)-F.Z s)):ℝ)/M h + (↑((b:ℤ)*((G.W s:ℤ)-F.W s)):ℝ)/N p) := by
    simp only [phase,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    ring
  rw [he]
  exact Rees.whole_iff (coprime p h).symm (M_pos _) (N_pos _) _ _

theorem Swap.nonintegral (e : Swap F G s i) {h p a b : ℕ} (ha : a < M h) (hb : b < N p)
    (good : (b ≠ 0 ∧ ¬(2:ℤ) ∣ deltaW (i+1) (G.L s i)) ∨
      (a ≠ 0 ∧ ¬(3:ℤ) ∣ deltaZ (i+1) (G.L s i))) :
    ¬ Whole (G.phase s h p a b - F.phase s h p a b) := by
  intro hh
  rw [e.whole_iff] at hh
  simp only [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hh
  rcases good with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · have ht := Nat.prime_two.coprime_iff_not_dvd.mpr
      (show ¬2 ∣ (deltaW (i+1) (G.L s i)).natAbs from fun hd => h₁ (Int.natCast_dvd.mpr hd))
    have hd := ((coprime p (s-(i+1))).mul_right (ht.pow_left p)).dvd_of_dvd_mul_right hh.2
    exact hb.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd)
  have ht := Nat.prime_three.coprime_iff_not_dvd.mpr
    (show ¬3 ∣ (deltaZ (i+1) (G.L s i)).natAbs from fun hd => h₁ (Int.natCast_dvd.mpr hd))
  have hd := ((coprime (F.E i) h).symm.mul_right (ht.pow_left h)).dvd_of_dvd_mul_right hh.1
  exact ha.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hd)

theorem Swap.bounded_success (e : Swap F G s i) {h p a b r : ℕ}
    (ha : a < M h) (hb : b < N p)
    (hr : 0 < r) (ht : Whole (r * frequency (F.E s) s h p a b))
    (good : (b ≠ 0 ∧ ¬(2:ℤ) ∣ deltaW (i+1) (G.L s i)) ∨
      (a ≠ 0 ∧ ¬(3:ℤ) ∣ deltaZ (i+1) (G.L s i))) (j : ℤ) :
    1/(r:ℝ) ≤ |G.phase s h p a b - F.phase s h p a b - j| := by
  have h₁ := (period _ _ _ _ _ _ _).mp ht
  have h₂ := (phase_period G s h p a b r h₁).sub (phase_period F s h p a b r h₁)
  rw [← mul_sub] at h₂
  exact whole_distance hr h₂ (e.nonintegral ha hb good) j

end Collatz.Rees.Schedule
