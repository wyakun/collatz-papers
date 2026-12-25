module

public import Collatz.Conditioning.Neighbours

/-!
# The binomial atom at an integral mean is maximal
-/

@[expose] public section

namespace Collatz.Conditioning

open Finset Rates Powers

noncomputable section

variable {p : ℝ} {n m k : ℕ}

lemma hill_left (hp : Bias p) (hm : (n:ℝ)*p = m) (hm' : m ≤ n) (hk : k < m) :
    atom p n k ≤ atom p n (k+1) := by
  have he : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m from hk)
  have h : ((k:ℝ)+1)*(1-p) ≤ ((n:ℝ)-k)*p := by linarith [hp.1]
  apply le_of_mul_le_mul_left _ (mul_pos (by positivity : 0 < (k:ℝ)+1) hp.compl.1)
  rw [adjacent p (hk.trans_le hm')]
  exact mul_le_mul_of_nonneg_right h (atom_nonneg hp _ _)

lemma hill_right (hp : Bias p) (hm : (n:ℝ)*p = m) (hl : m ≤ k) (hk : k < n) :
    atom p n (k+1) ≤ atom p n k := by
  have he : (m:ℝ) ≤ k := by exact_mod_cast hl
  have h : ((n:ℝ)-k)*p ≤ ((k:ℝ)+1)*(1-p) := by linarith [hp.2]
  apply le_of_mul_le_mul_left _ (mul_pos (by positivity : 0 < (k:ℝ)+1) hp.compl.1)
  rw [adjacent p hk]
  exact mul_le_mul_of_nonneg_right h (atom_nonneg hp _ _)

theorem at_mean (hp : Bias p) (hm : (n:ℝ)*p = m) (hm' : m ≤ n) (k : ℕ) :
    atom p n k ≤ atom p n m := by
  by_cases hn : n < k
  · rw [Bridge.atom_choose,Nat.choose_eq_zero_of_lt hn,Nat.cast_zero,zero_mul,zero_mul]
    exact atom_nonneg hp _ _
  rcases le_total k m with h|h
  · have H : ∀ t, k ≤ t → t ≤ m → atom p n k ≤ atom p n t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ t _ ih => exact fun hu => (ih (by omega)).trans (hill_left hp hm hm' hu)
    exact H m h le_rfl
  induction k,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k he ih => exact (hill_right hp hm he (by omega)).trans (ih (by omega))

lemma mean_pos (hp : Bias p) (h : m ≤ n) : 0 < atom p n m := by
  rw [Bridge.atom_choose]
  exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos h) (pow_pos hp.1 _))
    (pow_pos hp.compl.1 _)

end

end Collatz.Conditioning
