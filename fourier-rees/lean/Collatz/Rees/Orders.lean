module

public import Collatz.Rees.Characters

/-!
# Orders of the raw characters

Multiplying the two components by their respective units does
not change the order. Integral shifts are represented by integers
rather than by a rounding convention.
-/

@[expose] public section

namespace Collatz.Rees

def Whole (x : ℝ) := ∃ k : ℤ, x = k

lemma Whole.sub {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,(Int.cast_sub _ _).symm⟩

theorem whole_iff {A B : ℕ} (hc : A.Coprime B) (ha : 0 < A) (hb : 0 < B)
    (u v : ℤ) :
    Whole ((u:ℝ)/A + (v:ℝ)/B) ↔ (A:ℤ) ∣ u ∧ (B:ℤ) ∣ v := by
  have ha' : 0 < (A:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (B:ℝ) := by exact_mod_cast hb
  constructor
  · rintro ⟨k,hk⟩
    have hr : (u:ℝ)*B + v*A = k*((A:ℝ)*B) := by
      field_simp at hk
      linarith only [hk]
    have h : u*B + v*A = k*((A:ℤ)*B) := by exact_mod_cast hr
    constructor
    · apply Int.dvd_of_dvd_mul_left_of_gcd_one (b := u) (c := B)
      · exact ⟨k*B-v,by linarith only [h]⟩
      rw [Int.gcd_natCast_natCast]
      exact hc
    apply Int.dvd_of_dvd_mul_left_of_gcd_one (b := v) (c := A)
    · exact ⟨k*A-u,by linarith only [h]⟩
    rw [Int.gcd_natCast_natCast]
    exact hc.symm
  rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
  refine ⟨a+b,?_⟩
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  field_simp

lemma whole_nat (h p a b : ℕ) :
    Whole ((a:ℝ)/M h + (b:ℝ)/N p) ↔ M h ∣ a ∧ N p ∣ b := by
  simpa only [Int.cast_natCast,Int.natCast_dvd_natCast] using
    whole_iff (coprime p h).symm (M_pos _) (N_pos _) a b

theorem period (S s h p a b r : ℕ) :
    Whole (r * frequency S s h p a b) ↔ M h ∣ r*a ∧ N p ∣ r*b := by
  have he : r * frequency S s h p a b =
      (↑(r*a*N S):ℝ)/M h + (↑(r*b*M s):ℝ)/N p := by
    rw [frequency]
    simp only [Nat.cast_mul]
    ring
  rw [he,whole_nat]
  exact ⟨fun hh => ⟨(coprime S h).symm.dvd_of_dvd_mul_right hh.1,
    (coprime p s).dvd_of_dvd_mul_right hh.2⟩,
    fun hh => ⟨dvd_mul_of_dvd_left hh.1 _,dvd_mul_of_dvd_left hh.2 _⟩⟩

/-- Every period of ζ is a period of every phase at these coordinates. -/
theorem phase_period (F : Schedule) (s h p a b r : ℕ)
    (hr : M h ∣ r*a ∧ N p ∣ r*b) : Whole (r * F.phase s h p a b) := by
  have he : r * F.phase s h p a b =
      (↑(r*a*F.Z s):ℝ)/M h + (↑(r*b*F.W s):ℝ)/N p := by
    rw [Schedule.phase]
    simp only [Nat.cast_mul]
    ring
  rw [he,whole_nat]
  exact ⟨dvd_mul_of_dvd_left hr.1 _,dvd_mul_of_dvd_left hr.2 _⟩

lemma whole_distance {x : ℝ} {r : ℕ} (hr : 0 < r)
    (hx : Whole (r*x)) (hn : ¬ Whole x) (j : ℤ) : 1/(r:ℝ) ≤ |x-j| := by
  obtain ⟨k,hk⟩ := hx
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hne : k - (r:ℤ)*j ≠ 0 := by
    intro he
    apply hn
    refine ⟨j,mul_left_cancel₀ hp.ne' ?_⟩
    rw [hk,sub_eq_zero.mp he,Int.cast_mul,Int.cast_natCast]
  have h₁ : 1 ≤ |k - (r:ℤ)*j| := by rw [abs_eq_max_neg]; omega
  have h₂ : (1:ℝ) ≤ |(k:ℝ) - (r:ℝ)*j| := by exact_mod_cast h₁
  rw [← hk,← mul_sub,abs_mul,abs_of_pos hp,mul_comm] at h₂
  exact (div_le_iff₀ hp).mpr h₂

end Collatz.Rees
