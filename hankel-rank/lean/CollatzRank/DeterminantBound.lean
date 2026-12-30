module

public import CollatzRank.HankelTransport
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FieldSimp

/-! Integer and dyadic determinants for the two readings of the transport identity.
It suffices to use the Leibniz bound. No numerical logarithms are needed. -/

@[expose] public section
namespace CollatzRank
open Matrix
noncomputable section

def IntegralQ (q : ℚ) : Prop := ∃ z : ℤ, (z:ℚ) = q
def DyadicQ (q : ℚ) : Prop := ∃ d : ℕ, IntegralQ (2^d*q)

theorem IntegralQ.mul {a b : ℚ} (ha : IntegralQ a) (hb : IntegralQ b) : IntegralQ (a*b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨x*y, Int.cast_mul x y⟩

theorem IntegralQ.pow2 (d : ℕ) : IntegralQ (2^d) :=
  ⟨2^d,by push_cast; rfl⟩

theorem IntegralQ.mul_dyadic {a b : ℚ} (ha : IntegralQ a) (hb : DyadicQ b) :
    DyadicQ (a*b) := by
  obtain ⟨d,hd⟩ := hb
  exact ⟨d, by rw [mul_left_comm]; exact ha.mul hd⟩

theorem det_integral {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ}
    (h : ∀ i j, IntegralQ (A i j)) : IntegralQ A.det := by
  unfold IntegralQ at h
  choose f hf using h
  refine ⟨(Matrix.of f).det,?_⟩
  change (Int.castRingHom ℚ) (Matrix.of f).det = A.det
  rw [RingHom.map_det]
  exact congrArg Matrix.det (by ext i j; exact hf i j)

theorem det_dyadic {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ} (d : ℕ)
    (h : ∀ i j, IntegralQ (2^d * A i j)) : DyadicQ A.det := by
  have he : IntegralQ (((2:ℚ)^d • A).det) := det_integral h
  rw [det_smul, Fintype.card_fin, ← pow_mul] at he
  exact ⟨d*m,he⟩

theorem det_scaled_rows {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (k : Fin m → ℕ)
    (h : ∀ i j, IntegralQ (2^(k i) * A i j)) :
    IntegralQ (2^(∑ i, k i)*A.det) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← det_mul_column]
  exact det_integral h

theorem det_box {m D : ℕ} (hm : m ≤ D) {A : Matrix (Fin m) (Fin m) ℚ}
    {K : ℚ} (hk : 0 ≤ K) (h : ∀ i j, |A i j| ≤ K) :
    |A.det| ≤ (2^D * K)^m := by
  have he := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) h
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at he
  rw [mul_pow]
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hk _)
  have h₂ : m ≤ 2^D := hm.trans (Nat.lt_two_pow_self (n := D)).le
  exact_mod_cast (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left h₂ m)

/-- Clearing a power of two cannot mask divisibility by a power of three. -/
theorem dyadic_lower {x : ℚ} (hx : DyadicQ x) {u d : ℕ} {a : ℤ} (ha : a ≠ 0)
    (h : 3^u*x = 2^d*(a:ℚ)) : 2^d ≤ |x| := by
  obtain ⟨l, z, hz⟩ := hx
  have he : (3:ℤ)^u*z = 2^(d+l)*a := by
    have hq : (3:ℚ)^u*z = 2^(d+l)*(a:ℚ) := by
      rw [hz, pow_add]
      rw [mul_left_comm, h]; ring
    exact_mod_cast hq
  have cop : IsCoprime (3:ℤ) 2 := ⟨1,-1,by decide⟩
  have hdiv : (3:ℤ)^u ∣ a := cop.pow.dvd_of_dvd_mul_left ⟨z,he.symm⟩
  obtain ⟨k,hk⟩ := hdiv
  have hn := right_ne_zero_of_mul (show (3:ℤ)^u * k ≠ 0 by rwa [← hk])
  have hxk : x = 2^d * (k:ℚ) := by
    apply mul_left_cancel₀ (by positivity : (3:ℚ)^u ≠ 0)
    rw [h, hk]
    push_cast
    ring
  rw [hxk, abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ 2^d)]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Int.one_le_abs hn)

/-- If w₁ z₀ = z₁ w₀ and the two z-determinants have the displayed row
normalizations, the spacing of the clocks is paid for by |w₀| and |B|. -/
theorem det_two_readings {w₀ w₁ z₀ z₁ B : ℚ} {M T U D : ℕ}
    (he : w₁*z₀ = z₁*w₀) (hw₀ : IntegralQ w₀) (hw₁ : IntegralQ w₁)
    (hw : w₁ ≠ 0) (hz : z₀ ≠ 0)
    (h₀ : IntegralQ (2^T*z₀)) (h₁ : z₁ = 3^U/2^M * B) (hb : DyadicQ B)
    (hd : T + D ≤ M) : 2^D ≤ |w₀| * |B| := by
  have hi := hw₁.mul h₀
  obtain ⟨a, ha⟩ := hi
  have hn : a ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at ha
    exact (mul_ne_zero hw (mul_ne_zero (by positivity) hz)) ha.symm
  have h : 3^U*(w₀*B) = 2^(M-T)*(a:ℚ) := by
    rw [ha, show w₁*(2^T*z₀) = 2^T*(w₁*z₀) by ring, he, h₁,
      ← mul_assoc ((2:ℚ)^(M-T)), ← pow_add, Nat.sub_add_cancel (by omega : T ≤ M)]
    field_simp
  rw [← abs_mul]
  exact (pow_le_pow_right₀ (by norm_num) (by omega : D ≤ M-T)).trans
    (dyadic_lower (hw₀.mul_dyadic hb) hn h)

end
end CollatzRank
