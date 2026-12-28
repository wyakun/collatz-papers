module

public import Histories.Parent
public import Mathlib.Data.Int.GCD

/-! Comparing candidate last steps across different endpoints without dividing by 2 modulo an odd modulus. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma odd_row (n r : ℕ) : ∃ y ∈ rows n, y ≡ r [MOD 3^n] := by
  have h : 3^n%2 = 1 := by rw [Nat.pow_mod]; simp
  have hr := Nat.mod_lt r (by positivity : 0 < 3^n)
  by_cases ho : r%3^n%2 = 1
  · exact ⟨_,mem_rows.mpr ⟨by omega,ho⟩,Nat.mod_mod r _⟩
  refine ⟨r%3^n + 3^n, mem_rows.mpr ⟨by omega,?_⟩,?_⟩
  · omega
  rw [Nat.ModEq,Nat.add_mod_right,Nat.mod_mod]

lemma find_child_row (n r b : ℕ) :
    ∃ z ∈ rows (n+1), 2^b*z ≡ 3*r+1 [MOD 3^(n+1)] := by
  have h : 1 < 3^(n+1) := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left b).pow_right (n+1)) h
  have he : 2^b*u ≡ 1 [MOD 3^(n+1)] := hu.trans (Nat.mod_eq_of_lt h).symm
  obtain ⟨z,hz,hm⟩ := odd_row (n+1) (u*(3*r+1))
  refine ⟨z,hz,(hm.mul_left _).trans ?_⟩
  rw [← mul_assoc]
  simpa using he.mul_right (3*r+1)

lemma identify_prev (ha : 0 < a) (h : 2^a*y ≡ 3*r+1 [MOD 3^(n+1)]) :
    legal y a ∧ prev y a ≡ r [MOD 3^n] := by
  have hl : legal y a := by
    refine ⟨ha,?_⟩
    have he : 2^a*y%3 = (3*r+1)%3 := h.of_dvd (by rw [pow_succ]; exact dvd_mul_left _ _)
    omega
  rw [(legal_step hl).2,pow_succ'] at h
  exact ⟨hl,Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (h.add_right_cancel' 1)⟩

lemma table_extend (hy : y%2=1) (ha : 0 < a) (m : ℕ)
    (h : 2^a*y ≡ 3*r+1 [MOD 3^(m+1)]) :
    3*table m r + 1 ≤ 2^a * table (m+1) y := by
  obtain ⟨hl,he⟩ := identify_prev ha h
  obtain ⟨ho,hs⟩ := legal_step hl
  obtain ⟨x,k,g,hk,hp⟩ := table_attains ho m
  have ht := (hp.snoc hy ha hs).le_table (Nat.succ_le_succ hk)
  rw [up,table_period he,div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^a)] at ht
  exact ht

lemma lift_congruence {d e : ℕ} (h : 2^b*z ≡ 2^a*y [MOD 3^(m+1)])
    (he : b+e = d+a) : 2^e*y ≡ 2^d*z [MOD 3^(m+1)] := by
  apply Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left (m+1)).pow_right b)
  rw [← mul_assoc,← pow_add,he,pow_add 2 d a,mul_assoc,mul_left_comm (2^b)]
  exact (h.mul_left _).symm

lemma scaled_compare (hy : y%2 = 1) (hz : z%2 = 1)
    (h : 2^b*z ≡ 2^a*y [MOD 3^(n+1)]) (hc : ∀ d, legal z d → b < d+a)
    (hk : k ≤ n+1) :
    2^b * table k z ≤ 2^a * table k y := by
  cases k with
  | zero => simp [table]
  | succ m =>
    obtain ⟨x,k,g,hk',hp⟩ := table_attains hz (m+1)
    generalize hval : table (m+1) z = v at hp ⊢
    cases hp with
    | nil => simpa only [mul_zero] using
        (mul_nonneg (by positivity : (0:ℝ) ≤ 2^a) (table_nn (m+1) y))
    | @snoc r z k d g f hp _ hd he =>
      have hb := hc d (step_legal hd he).1
      let e := d+a-b
      have heq : b+e = d+a := by unfold e; omega
      have he' := lift_congruence (h.of_dvd (pow_dvd_pow 3 hk)) heq
      rw [he] at he'
      have h' := table_extend hy (show 0 < e by unfold e; omega) m he'
      have hs : (2:ℝ)^b * 2^e = 2^d * 2^a := by rw [← pow_add,heq,pow_add]
      have hle := hp.le_table (show k ≤ m by omega)
      rw [up,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^d),
        ← mul_assoc,← hs,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [hle,h']) (by positivity)

end
end Collatz.Histories
