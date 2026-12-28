module

public import Histories.Rows
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counting points of an injective orbit segment by shortcut parity words. The clock includes every division by two. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def Simple (n x : ℕ) : Prop := ∀ ⦃i j : ℕ⦄, i < n → j < n → U^[i] x = U^[j] x → i = j

lemma Simple.mono (h : Simple n x) (hk : k ≤ n) : Simple k x :=
  fun _ _ hi hj => h (hi.trans_le hk) (hj.trans_le hk)

lemma zero_run (a y : ℕ) : T^[a] (2^a*y) = y ∧ oddCount (2^a*y) a = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Nat.mul_assoc,iterate_succ_apply,Nat.add_comm a,oddCount_add,
      iterate_one,T_even,ih.2]
    simp [oddCount,ih.1]

lemma clock_step (hx : x%2=1) (ha : 0 < a) (he : 2^a*y=3*x+1) :
    T^[a] x = y ∧ oddCount x a = 1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ',Nat.mul_assoc,← double_T_odd hx] at he
  have ht := (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) he).symm
  rw [iterate_succ_apply,Nat.succ_eq_add_one a,Nat.add_comm a,oddCount_add,
    iterate_one,ht,(zero_run a y).2]
  simp [oddCount,hx,(zero_run a y).1]

lemma clock (hx : x%2=1) (k : ℕ) :
    T^[dur k x] x = U^[k] x ∧ oddCount x (dur k x) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ht,hc⟩ := clock_step (odd_iter hx k) (exp_pos' (odd_iter hx k)) (exponent_eq _)
    rw [dur_succ,oddCount_add,ih.1,ih.2,hc,iterate_succ_apply',Nat.add_comm (dur k x),
      iterate_add_apply,ih.1,ht]
    exact ⟨rfl,rfl⟩

def wordWeight (w : Bits m) : ℕ := ∏ i, 2^(w i).toNat

theorem parity_sum (m : ℕ) : ∑ w : Bits m, wordWeight w = 3^m := by
  unfold wordWeight
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool) (fun _ b => (2:ℕ)^b.toNat)]
  simp

lemma wordWeight_eq (x m : ℕ) : wordWeight (bits x m) = 2^oddCount x m := by
  rw [wordWeight,prod_pow_eq_pow_sum,sum_fin_eq_sum_range]
  exact congrArg (fun z => (2:ℕ)^z) (ones_bits x (le_refl m))

lemma high_card (hx : x%2 = 1) (hs : Simple n x) {I : Finset ℕ}
    (hI : ∀ i ∈ I, i < n ∧ U^[i] x < 2^m ∧ dur k (U^[i] x) ≤ m) :
    I.card * 2^k ≤ 3^m := by
  rw [← parity_sum,← smul_eq_mul,← Finset.sum_const]
  apply sum_le_sum_of_injOn (fun i => bits (U^[i] x) m)
  · intro i hi j hj he
    obtain ⟨hi,hu,_⟩ := hI i hi
    obtain ⟨hj,hv,_⟩ := hI j hj
    exact hs hi hj (((bits_iff _ _ _).mp he).eq_of_lt_of_lt hu hv)
  · exact subset_univ _
  · intro i hi
    rw [wordWeight_eq]
    apply Nat.pow_le_pow_right (by decide)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (hI i hi).2.2
    rw [hd,oddCount_add,(clock (odd_iter hx i) k).2]
    omega
  · exact fun _ _ _ => Nat.zero_le _

lemma low_image (hx : x%2 = 1) (hu : x < 2^m) (hd : m ≤ dur k x) :
    U^[k] x < 2 * 3^k := by
  have h : (x:ℝ) < 2^dur k x := by
    exact_mod_cast hu.trans_le (Nat.pow_le_pow_right (by decide) hd)
  have hg : gain k x * x < 3^k := by
    rw [gain,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left h (by positivity)
  have hb := (actual hx k).intercept.2
  have h₃ : (3/2:ℝ)^k ≤ 3^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hr : (U^[k] x:ℝ) < 2*3^k := by
    linarith only [orbit_affine k x,hb,h₃,hg]
  exact_mod_cast hr

end
end Collatz.Histories
