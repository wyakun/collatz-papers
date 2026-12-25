module

public import Collatz.Subspace.Bound

/-!
# Separation inside a bin for the six-segment argument

In the cycle application A = 3^q, B = 2^H and F = 3^b. Two
solutions in the same bin give differences u,z,z' satisfying
D u = A z − B z'. The conclusion concerns a residue of u, even
if the actual integer need not be unique.
-/

@[expose] public section

namespace Collatz.Subspace

variable {A B D F z z' u T : ℤ} {r : ℕ}

theorem Uniform.segment (h : Uniform r T) (hc : Opposite A B) (hF : F ∣ A)
    (hd : F.gcd D = 1) (hp : 0 < D) (he : D*u = A*z - B*z')
    (hsmall : |D*u| < B) (ht : T * |z| < B)
    (hpow : (|z| * |D*u|)^r * height (A*z) (B*z') ≤ B^r) : F ∣ u := by
  obtain ⟨ha,hb⟩ := hc.pos
  by_cases hx : A*z = 0
  · have hdiv : B ∣ D*u := by rw [he,hx,zero_sub]; exact dvd_neg.mpr (dvd_mul_right _ _)
    have hu := (mul_eq_zero.mp (multiple_vanish hdiv hsmall)).resolve_left hp.ne'
    rw [hu]
    exact dvd_zero _
  by_cases hy : B*z' = 0
  · have hdiv : A ∣ D*u := by rw [he,hy,sub_zero]; exact dvd_mul_right _ _
    exact Int.dvd_of_dvd_mul_right_of_gcd_one (hF.trans hdiv) hd
  by_cases hxy : A*z = B*z'
  · rw [hxy,sub_self] at he
    rw [(mul_eq_zero.mp he).resolve_left hp.ne']
    exact dvd_zero _
  have hg : (|A*z| * |A*z - B*z'|)^r * height (A*z) (B*z') ≤ (A*B)^r := by
    rw [← he,abs_mul,abs_of_pos ha,mul_assoc A, mul_pow A, mul_assoc, mul_pow A]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hu := (h A B (A*z) (B*z') hc (dvd_mul_right _ _) (dvd_mul_right _ _)
    hx hy hxy hg).2
  rw [abs_mul,abs_of_pos ha,mul_left_comm T] at hu
  exact (ht.not_ge ((mul_le_mul_iff_right₀ ha).mp hu)).elim

theorem segment_scale (ext : External.Schlickewei23) {r : ℕ} (hr : 0 < r) :
    ∃ T : ℤ, 0 < T ∧ ∀ P A B D F u z z' : ℤ, T < P →
      Opposite A B → F ∣ A → F.gcd D = 1 → 0 < D →
      D*u = A*z - B*z' → |D*u| < B →
      P * |z| ≤ B → P * |z| * |D*u| ≤ B →
      height (A*z) (B*z') ≤ P^r → F ∣ u := by
  obtain ⟨T,hT,h⟩ := uniform ext hr
  refine ⟨T,hT,?_⟩
  intro P A B D F u z z' hP hc hF hd hp he hh h1 h2 h3
  apply h.segment hc hF hd hp he hh
  · by_cases hz : z = 0
    · simpa [hz] using hc.pos.2
    exact (mul_lt_mul_of_pos_right hP (abs_pos.mpr hz)).trans_le h1
  have pp : 0 < P := hT.trans hP
  calc
    _ ≤ (|z| * |D*u|)^r * P^r := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (P * |z| * |D*u|)^r := by rw [← mul_pow]; ring
    _ ≤ B^r := pow_le_pow_left₀ (by positivity) h2 _

/-- In the other case all z vanish and only coprimality with
the binary modulus is needed. -/
theorem zero_segment (h : B.gcd D = 1) (he : D*u = -(B*z')) : B ∣ u :=
  Int.dvd_of_dvd_mul_right_of_gcd_one
    (by rw [he]; exact dvd_neg.mpr (dvd_mul_right _ _)) h

end Collatz.Subspace
