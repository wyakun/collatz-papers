module

public import Collatz.Rates.Atoms

/-!
# Waiting for a fixed number of zeros

At each length, the mass of the atom is the probability of crossing to
the next zero count at the following step, divided by the zero bias.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {q : ℝ} {n s : ℕ}

def zc (w : Bits n) := n - count w

lemma zc_step (b : Bool) (w : Bits n) :
    zc (startBit b w) = zc w + (1-b.toNat) := by
  unfold zc
  rw [count_step]
  have hh := count_le w
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

lemma zc_cast (w : Bits n) : (zc w:ℝ) = (n:ℝ) - count w := Nat.cast_sub (count_le w)

lemma zc_le (w : Bits n) : zc w ≤ n := Nat.sub_le _ _

lemma zc_mean (q : ℝ) (n : ℕ) :
    E q (fun w : Bits n => (zc w:ℝ)) = n*(1-q) := by
  simp only [zc_cast,E_sub,E_const,mean]
  ring

noncomputable def hit (q : ℝ) (s n : ℕ) := prob q (fun w : Bits n => zc w = s)

noncomputable def passed (q : ℝ) (s n : ℕ) := prob q (fun w : Bits n => s < zc w)

lemma hit_nonneg (hq : Bias q) (s n : ℕ) : 0 ≤ hit q s n := prob_nonneg hq _

lemma hit_zero (q : ℝ) (h : n < s) : hit q s n = 0 :=
  prob_empty q fun w he => by have := zc_le w; omega

lemma passed_zero (q : ℝ) (s : ℕ) : passed q s 0 = 0 :=
  prob_empty q fun w h => by have := zc_le w; omega

lemma passed_step (q : ℝ) (s n : ℕ) :
    passed q s (n+1) - passed q s n = (1-q)*hit q s n := by
  have he : prob q (fun w : Bits n => s < zc w + 1) = passed q s n + hit q s n := by
    unfold passed hit prob
    rw [← E_add]
    apply E_congr
    intro w
    split_ifs <;> norm_num <;> omega
  unfold passed
  rw [prob_step]
  simp only [zc_step,Bool.toNat_true,Bool.toNat_false,Nat.sub_self,Nat.add_zero,Nat.sub_zero]
  rw [he]
  unfold passed
  ring

theorem waiting (q : ℝ) (s n : ℕ) :
    (1-q) * ∑ i ∈ range n, hit q s i = passed q s n := by
  rw [mul_sum]
  simp only [← passed_step,sum_range_sub,passed_zero,sub_zero]

theorem waiting_upper (hq : Bias q) (s n : ℕ) :
    ∑ i ∈ range n, hit q s i ≤ 1/(1-q) := by
  rw [le_div_iff₀ hq.compl.1,mul_comm,waiting]
  exact prob_le_one hq _

lemma passed_bound (hq : Bias q) (s n : ℕ) :
    (n:ℝ)*(1-q) ≤ s + n * passed q s n := by
  have he (w : Bits n) : (zc w:ℝ) ≤ s + n * (if s < zc w then (1:ℝ) else 0) := by
    split
    · rw [mul_one]
      exact_mod_cast (show zc w ≤ s+n by have := zc_le w; omega)
    rw [mul_zero,add_zero]
    exact_mod_cast (show zc w ≤ s by omega)
  have hh := E_mono hq he
  rw [zc_mean,E_add,E_const,E_mul] at hh
  have hi : E q (fun w : Bits n => if s < zc w then (1:ℝ) else 0) = passed q s n := by
    unfold passed prob
    apply E_congr
    intro w
    split <;> rfl
  rw [hi] at hh
  exact hh

theorem waiting_lower (hq : Bias q) {c : ℝ} (hc : 0 ≤ c) (hn : 0 < n)
    (hs : (s:ℝ) + n*c ≤ n*(1-q)) : c ≤ ∑ i ∈ range n, hit q s i := by
  have hp : c ≤ passed q s n := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
    linarith only [passed_bound hq s n,hs]
  rw [← waiting] at hp
  apply le_of_mul_le_mul_left _ hq.compl.1
  exact (mul_le_of_le_one_left hc hq.compl.2.le).trans hp

lemma hit_more (hq : Bias q) (s n : ℕ) :
    q * hit q s n ≤ hit q s (n+1) := by
  unfold hit
  rw [prob_step]
  simp only [zc_step,Bool.toNat_true,Bool.toNat_false,Nat.sub_self,Nat.add_zero,Nat.sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg hq.compl.1.le (prob_nonneg hq _))

lemma hit_pad (hq : Bias q) {n m d : ℕ} (s : ℕ) (hn : n ≤ m) (hm : m ≤ n+d) :
    q^d * hit q s n ≤ hit q s m := by
  induction d generalizing m with
  | zero =>
    rw [show m = n by omega,pow_zero,one_mul]
  | succ d ih =>
    by_cases he : m = n
    · rw [he]
      exact mul_le_of_le_one_left (hit_nonneg hq _ _) (pow_le_one₀ hq.1.le hq.2.le)
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (m := m-1) (by omega) (by omega)) hq.1.le).trans
      (by simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using hit_more hq s (m-1))

end Collatz.Rates
