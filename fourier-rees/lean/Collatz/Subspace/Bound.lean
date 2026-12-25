module

public import Collatz.Subspace.Lines

/-!
# Effective inequalities after a finite-line bound

For separated frequencies the useful contradiction is a gap much
smaller than the first power. For a segment of a cycle it is a
small coefficient of the first power. The powers themselves are
always kept intact.
-/

@[expose] public section

namespace Collatz.Subspace

variable {A B T D Z R : ℤ} {r : ℕ}

lemma divisor_lower {a x : ℤ} (hd : a ∣ x) (hne : x ≠ 0) : a ≤ |x| :=
  Int.le_of_dvd (abs_pos.mpr hne) (by rwa [dvd_abs])

lemma multiple_vanish {a x : ℤ} (hd : a ∣ x) (h : |x| < a) : x = 0 := by
  by_contra hx
  exact h.not_ge (divisor_lower hd hx)

lemma height_bound (ha : 0 < A) (hb : 0 < B) (hd : |D| < B) (hz : Z ≠ 0)
    (hs : |Z| ≤ A) :
    |B*Z+D| ≤ 2*B * |Z| ∧ height (B*Z+D) (B*Z) ≤ 2*A*B := by
  have hu : B ≤ |B*Z| := divisor_lower (dvd_mul_right _ _) (mul_ne_zero hb.ne' hz)
  have he : |B*Z| = B * |Z| := by rw [abs_mul,abs_of_pos hb]
  have hx : |B*Z+D| ≤ 2*B * |Z| := by
    have hh := abs_add_le (B*Z) D
    linarith only [he,hu,hh,hd]
  have hy := mul_le_mul_of_nonneg_left hs hb.le
  exact ⟨hx,max_le (by linarith only [hx,hy])
    (by linarith only [hy,he,mul_pos ha hb])⟩

lemma small_product (hc : Opposite A B) (hp : 0 < R) (hz : Z ≠ 0)
    (hs : R * |Z| ≤ A) (hd : |D| < B)
    (he : (2 * |D|)^r * (2*A*B) ≤ R^r) :
    (|B*Z+D| * |(B*Z+D)-B*Z|)^r * height (B*Z+D) (B*Z) ≤ (A*B)^r := by
  obtain ⟨ha,hb⟩ := hc.pos
  have ht : |Z| ≤ A :=
    (le_mul_of_one_le_left (abs_nonneg _) (by omega : 1 ≤ R)).trans hs
  obtain ⟨h1,h2⟩ := height_bound ha hb hd hz ht
  rw [add_sub_cancel_left]
  calc
    _ ≤ (2*B * |Z| * |D|)^r * (2*A*B) := by
      apply mul_le_mul _ h2 (le_max_of_le_left (abs_nonneg _)) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) _
    _ = ((2 * |D|)^r * (2*A*B)) * (B * |Z|)^r := by
      rw [show 2*B * |Z| * |D| = 2 * |D| * (B * |Z|) by ring,mul_pow]
      ring
    _ ≤ R^r * (B * |Z|)^r := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (R * |Z| * B)^r := by rw [← mul_pow]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hs hb.le) _

/-- Equal records with a small frequency difference. In the Fourier
application R is the growth of the inverse modulus and B its final
value. The larger R > A case does not need a line theorem. -/
theorem Uniform.frequency (h : Uniform r T) (ht : 0 < T)
    (hc : Opposite A B) (hp : 0 < R) (hs : R * |Z| ≤ A)
    (ha : T * |D| < A) (hb : |D| < B)
    (he : (2 * |D|)^r * (2*A*B) ≤ R^r)
    (hdiv : A ∣ B*Z+D) : D = 0 := by
  by_contra hd
  have hD : |D| < A :=
    lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (by omega : 1 ≤ T)) ha
  have hz : Z ≠ 0 := by
    rintro rfl
    simp only [mul_zero,zero_add] at hdiv
    exact hd (multiple_vanish hdiv hD)
  have hy := mul_ne_zero hc.pos.2.ne' hz
  have hx : B*Z+D ≠ 0 := by
    intro heq
    have e : B*Z = -D := eq_neg_of_add_eq_zero_left heq
    have h₁ := divisor_lower (dvd_mul_right B Z) hy
    rw [e,abs_neg] at h₁
    exact hb.not_ge h₁
  have hh := h A B (B*Z+D) (B*Z) hc hdiv (dvd_mul_right _ _) hx hy
    (by omega) (small_product hc hp hz hs hb he)
  have h₁ := hh.1
  rw [add_sub_cancel_left] at h₁
  exact ha.not_ge ((divisor_lower hdiv hx).trans h₁)

end Collatz.Subspace
