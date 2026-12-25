module

public import Collatz.Rees.Phase

/-!
# One more letter from the right

U and V are the balanced representatives of a hypothetical
exchange. After one letter the remaining rank may stay the same
or drop by one. The congruence and the even case hold for any
positive smaller rank.
-/

@[expose] public section

namespace Collatz.Rees

variable {i k l : ℕ}

theorem right_step (hk : 0 < k) (hi : k ≤ i) (l : ℕ) :
    ∃ c : ℤ, 2 * deltaW k (l+1) = deltaW i l + M k*c ∧
      deltaZ k (l+1) = M (i-k) * deltaZ i l + N (l+1)*c := by
  apply common_shift (coprime (l+1) k) (M_pos k)
  have h₁ := exchange_unit hk (l+1)
  have h₂ := exchange_unit (hk.trans_le hi) l
  have e : M k * M (i-k) = M i := by rw [← M_add,Nat.add_sub_of_le hi]
  rw [show N (l+1+1) = N (l+1)*2 from N_add _ _,Nat.cast_mul,Nat.cast_ofNat] at h₁
  rw [← mul_assoc (M k:ℤ),← Nat.cast_mul,e,← mul_assoc,h₁,h₂]

lemma right_same (hi : 0 < i) (l : ℕ) :
    ∃ c : ℤ, -1 ≤ c ∧ c ≤ 1 ∧ 2 * deltaW i (l+1) = deltaW i l + M i*c ∧
      deltaZ i (l+1) = deltaZ i l + N (l+1)*c := by
  obtain ⟨c,hc,hv⟩ := right_step hi le_rfl l
  rw [Nat.sub_self,show M 0 = 1 from rfl,Nat.cast_one,one_mul] at hv
  have h₁ := W_balanced i l
  have h₂ := W_balanced i (l+1)
  rw [abs_eq_max_neg] at h₁ h₂
  have hp : 0 < (M i:ℤ) := by exact_mod_cast M_pos i
  refine ⟨c,?_,?_,hc,hv⟩
  · by_contra! hn
    have hh := mul_le_mul_of_nonneg_left (show c ≤ -2 by omega) hp.le
    omega
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left (show 2 ≤ c by omega) hp.le
  omega

lemma even_carry (he : (2:ℤ) ∣ deltaW i l) {c : ℤ}
    (hc : 2 * deltaW k (l+1) = deltaW i l + M k*c) : (2:ℤ) ∣ c := by
  have hd : (2:ℤ) ∣ (M k:ℤ)*c := by
    obtain ⟨a,ha⟩ := he
    exact ⟨deltaW k (l+1) - a,by linarith only [hc,ha]⟩
  apply Int.dvd_of_dvd_mul_right_of_gcd_one hd
  exact (Int.gcd_natCast_natCast (N 1) (M k)).trans (coprime 1 k)

theorem even_step (hk : 0 < k) (hi : k ≤ i) (he : (2:ℤ) ∣ deltaW i l) :
    2 * |deltaW k (l+1)| ≤ |deltaW i l| := by
  obtain ⟨c,hc,_⟩ := right_step hk hi l
  have hd := even_carry he hc
  have h := W_balanced k (l+1)
  have hp : 0 < (M k:ℤ) := by exact_mod_cast M_pos k
  rw [abs_eq_max_neg] at h
  rw [abs_eq_max_neg,abs_eq_max_neg]
  rcases lt_trichotomy c 0 with h1|h1|h1
  · have hh := mul_le_mul_of_nonneg_left (show c ≤ -2 by omega) hp.le
    omega
  · rw [h1,mul_zero] at hc
    omega
  have hh := mul_le_mul_of_nonneg_left (show 2 ≤ c by omega) hp.le
  omega

theorem even_exact (hk : 0 < k) (hi : k ≤ i) (he : (2:ℤ) ∣ deltaW i l)
    (hsmall : |deltaW i l| < (M k:ℤ)) :
    2 * deltaW k (l+1) = deltaW i l := by
  obtain ⟨c,hc,_⟩ := right_step hk hi l
  have hd := even_carry he hc
  have hp : 0 < (M k:ℤ) := by exact_mod_cast M_pos k
  have h := W_balanced k (l+1)
  rw [abs_eq_max_neg] at h hsmall
  rcases lt_trichotomy c 0 with h1|h1|h1
  · have hh := mul_le_mul_of_nonneg_left (show c ≤ -2 by omega) hp.le
    omega
  · rw [h1,mul_zero,add_zero] at hc
    exact hc
  have hh := mul_le_mul_of_nonneg_left (show 2 ≤ c by omega) hp.le
  omega

lemma N_unit (L : ℕ) : ¬(3:ℤ) ∣ (N L:ℤ) := by
  intro hd
  have h : M 1 ∣ N L := Int.natCast_dvd_natCast.mp hd
  have h1 : M 1 ∣ Nat.gcd (N L) (M 1) := Nat.dvd_gcd h (dvd_refl _)
  rw [(coprime L 1).gcd_eq_one] at h1
  exact (by decide : ¬M 1 ∣ 1) h1

/-- When U is odd, a zero letter makes the next V a unit at
three if V was divisible by three. -/
theorem odd_step_unit (hi : 0 < i) (ho : ¬(2:ℤ) ∣ deltaW i l)
    (hv : (3:ℤ) ∣ deltaZ i l) : ¬(3:ℤ) ∣ deltaZ i (l+1) := by
  obtain ⟨c,h1,h2,hc,hz⟩ := right_same hi l
  have hn : c ≠ 0 := by
    intro he
    rw [he,mul_zero,add_zero] at hc
    exact ho ⟨_,hc.symm⟩
  have hu := N_unit (l+1)
  rcases (show c = -1 ∨ c = 1 by omega) with rfl|rfl <;>
    rw [hz] <;> simp only [mul_neg_one,mul_one] <;> omega

/-- When |U|/3^i ≥ 1/3 with U even, the two choices of
the next letter produce values of opposite parity. -/
theorem even_fork (hk : 0 < k) (he : (2:ℤ) ∣ deltaW (k+1) l)
    (hbig : (M k:ℤ) ≤ |deltaW (k+1) l|) :
    (2:ℤ) ∣ deltaW (k+1) (l+1) ↔ ¬(2:ℤ) ∣ deltaW k (l+1) := by
  obtain ⟨c,hc,_⟩ := right_step hk (show k ≤ k+1 by omega) l
  have hd := even_carry he hc
  have hu := W_balanced (k+1) l
  have hv := W_balanced k (l+1)
  have hz := even_exact (by omega : 0 < k+1) le_rfl he (by omega)
  have hh : M (k+1) = M k * 3 := M_add _ _
  rw [hh,Nat.cast_mul,Nat.cast_ofNat] at hu
  rw [abs_eq_max_neg] at hu hv hbig
  have hp : 0 < (M k:ℤ) := by exact_mod_cast M_pos k
  have hc' : c = -2 ∨ c = 2 := by
    have hu' : c < 3 := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left hn hp.le
      omega
    have hl' : -3 < c := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left hn hp.le
      omega
    have hz' : c ≠ 0 := by
      intro hz'
      rw [hz',mul_zero] at hc
      omega
    omega
  have hm := M_odd k
  rcases hc' with rfl|rfl <;> omega

end Collatz.Rees
