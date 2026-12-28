module

public import Histories.Fixed

/-! The all-one word supplies a nontrivial label and dominates all starts outside a single period. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def onesStart (n : ℕ) := 2^(n+1) - 1

lemma table_bound (hy : y%2 = 1) (n : ℕ) : table n y ≤ (3/2:ℝ)^n - 1 := by
  obtain ⟨x,k,g,hk,h⟩ := table_attains hy n
  exact h.intercept.2.trans (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) hk) _)

lemma maximal_wins (hx : x%2 = 1) (hn : 0 < n)
    (hb : bias n x = (3/2:ℝ)^n-1) : Win n x := by
  have hu := odd_iter hx n
  refine ⟨hx,le_antisymm ((actual hx n).le_table le_rfl)
    ((table_bound hu n).trans_eq hb.symm),?_⟩
  rw [hb]
  exact (table_bound hu (n-1)).trans_lt (sub_lt_sub_right
    (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<3/2) (by omega : n-1<n)) _)

lemma ones_data (h : x+1 = 2^(n+1)*u) :
    x%2 = 1 ∧ gain n x = (3/2:ℝ)^n ∧ U^[n] x+1 = 2*3^n*u := by
  have hx : x%2 = 1 := by rw [pow_succ',mul_assoc] at h; omega
  refine ⟨hx,?_⟩
  induction n generalizing x u with
  | zero =>
    simpa [gain] using h
  | succ n ih =>
    have hb : x+1 = 2*(2^(n+1)*u) := by rwa [← mul_assoc,← pow_succ']
    have ha : x+1 = 4*(2^n*u) := by rw [hb,pow_succ',mul_assoc]; omega
    have ho : ((3*x+1)/2)%2 = 1 := by omega
    obtain ⟨hu,he'⟩ := step_values (x := x) (a := 1) (by norm_num; omega) ho
    have h' : U x+1 = 2^(n+1)*(3*u) := by
      rw [hu,mul_left_comm]
      omega
    obtain ⟨hg,hc⟩ := ih h' (odd_part _)
    rw [iterate_succ_apply,show gain (n+1) x = gain 1 x * gain n (U x) by
      rw [Nat.add_comm n 1,gain_add,iterate_one],hg,
      show gain 1 x = (3:ℝ)/2 by simp [gain,dur,itinerary,he'],pow_succ',pow_succ']
    exact ⟨rfl,by rw [hc];ring⟩

lemma ones_bias (h : x+1 = 2^(n+1)*u) :
    bias n x = (3/2:ℝ)^n-1 := by
  obtain ⟨_,hg,hy⟩ := ones_data h
  have hx' : (x:ℝ)+1 = 2^(n+1)*u := by exact_mod_cast h
  have hy' : (U^[n] x:ℝ)+1 = 2*3^n*u := by exact_mod_cast hy
  rw [bias,hg,div_pow]
  rw [pow_succ] at hx'
  field_simp
  linarith only [congrArg (fun v => (3:ℝ)^n*v) hx',congrArg (fun v => (2:ℝ)^n*v) hy']

lemma ones_eq (n : ℕ) : onesStart n+1 = 2^(n+1) :=
  Nat.sub_add_cancel (show 0 < (2:ℕ)^(n+1) by positivity)

lemma ones_gt (hn : 0 < n) : 1 < onesStart n := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show 2 ≤ n+1 by omega)
  have := ones_eq n
  omega

lemma ones_win (hn : 0 < n) : Win n (onesStart n) := by
  have h := (ones_eq n).trans (Nat.mul_one _).symm
  exact maximal_wins (ones_data h).1 hn (ones_bias h)

theorem ones_label (hn : 0 < n) : onesStart n ∈ labels n :=
  mem_labels.mpr ⟨ones_win hn,row_of_small (ones_win hn).1 (by have := ones_eq n; omega)⟩

theorem ones_score (hn : 0 < n) : score n (onesStart n) = toll (onesStart n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let x := onesStart (k+1)
  have h : U x+1 = 2^(k+1)*3 := by
    have hx : x+1 = 4*2^k := by
      rw [show (4:ℕ)*2^k=2^((k+1)+1) by rw [pow_succ,pow_succ]; ring]
      exact ones_eq _
    have ho : ((3*x+1)/2)%2=1 := by omega
    rw [(step_values (x := x) (a := 1) (by norm_num; omega) ho).1,pow_succ]
    omega
  have hv : cost k (U x) = value k (U^[k] (U x)) := by
    rw [cost_eq_iff (odd_part x)]
    exact le_antisymm ((actual (odd_part x) k).le_table le_rfl)
      ((table_bound (odd_iter (odd_part x) k) _).trans_eq (ones_bias h).symm)
  change score (k+1) x = toll x
  rw [score,ite_eq_left (show Win (k+1) x from ones_win hn),signed,cost_cons,
    iterate_succ_apply,Nat.add_sub_cancel,hv,add_sub_cancel_right]

lemma outside_large (h : Win n x) (ho : x ∉ labels n) : onesStart n < x := by
  have hn : ¬x < 2^(n+1) := fun hx => ho (mem_labels.mpr ⟨h,row_of_small h.1 hx⟩)
  have := ones_eq n
  omega

end
end Collatz.Histories
