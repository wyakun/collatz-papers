module

public import Weights.Basin

/-! The terminal residue at 119/431 lifts an ordinary Collatz history
to an integer history for the map with additive term 431. -/

@[expose] public section

namespace Collatz.Weights
namespace Slow

open Histories B2 Function Finset Clock
open scoped Classical

noncomputable section

variable {x y s n t k m a b q d r i : ℕ}

lemma lift_link (hm : leads m) (ha : 0 < a) (hr : 431*y ≡ m [MOD 3^(n+1)])
    (he : 2^a*y = 3*x+1) :
    ∃ b : ℕ, b%2 = 1 ∧ 2^a*m = 3*b+431 ∧ step^[a] b = m ∧ 431*x ≡ b [MOD 3^n] := by
  have ht : 3*(431*x)+431 ≡ 2^a*m [MOD 3^(n+1)] := by
    rw [show 3*(431*x)+431 = 2^a*(431*y) by rw [mul_left_comm (2^a),he]; ring]
    exact hr.mul_left _
  have hu : 2^a*m%3 = 431%3 := by
    have hv := ht.symm.of_dvd (show 3 ∣ 3^(n+1) from dvd_pow_self _ (by omega))
    exact hv.trans (by unfold Nat.ModEq; omega)
  obtain ⟨b,hb,_,hd,hp⟩ := antecedent hm ha hu
  rw [hd,pow_succ'] at ht
  exact ⟨b,hb,hd,hp,Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (ht.add_right_cancel' 431)⟩

lemma lift_record (hx : x%2=1) (hm : leads m) (ho : m%2=1)
    (hr : 431*U^[n] x ≡ m [MOD 3^n]) :
    ∃ b : ℕ, b%2=1 ∧ step^[dur n x] b = m ∧
      431*bias n x+Histories.gain n x*b = m := by
  induction n generalizing m with
  | zero => exact ⟨m,ho,rfl,by simp [bias,Histories.gain]⟩
  | succ n ih =>
    obtain ⟨r,hr',he,hs,ht⟩ := lift_link hm (gap_pos hx _) hr (last_eq n x)
    obtain ⟨b,hb,hb',h⟩ := ih (leads_pre hm hs) hr' ht
    refine ⟨b,hb,?_,?_⟩
    · rw [after,add_comm,iterate_add_apply,hb',hs]
    have hv : (2:ℝ)^lastGap n x*m = 3*r+431 := by exact_mod_cast he
    rw [bias_succ,gain_succ,up,scale]
    unfold lastGap at hv
    field_simp
    linear_combination 3*h - hv

def slowGain (n : ℕ) : ℝ := (3:ℝ)^n / 2^Clock.limit n

lemma slowGain_pos (n : ℕ) : 0 < slowGain n := by unfold slowGain; positivity

lemma clock_inc (n : ℕ) : Clock.limit n + 2 ≤ Clock.limit (n+1) := by
  unfold Clock.limit
  omega

lemma slowGain_step (n : ℕ) : slowGain (n+1) ≤ slowGain n * (3/4) := by
  unfold slowGain
  calc
    _ ≤ (3:ℝ)^(n+1)/2^(Clock.limit n + 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (clock_inc _))
    _ = _ := by rw [pow_succ,pow_add]; ring

lemma slowGain_anti : StrictAnti slowGain := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact (slowGain_step n).trans_lt (by linarith [slowGain_pos n])

lemma priced (hn : n ≤ k) (hs : s ≤ Clock.limit n) :
    slowGain k ≤ (3:ℝ)^n / 2^s := by
  apply (slowGain_anti.antitone hn).trans
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hs)

theorem least_attaining (hy : y%2=1) (n:ℕ) :
    ∃ k ≤ n, (∀ j<k, table j y < table n y) ∧
      ∃ x, x%2=1 ∧ U^[k] x=y ∧ bias k x=table n y ∧ dur k x ≤ Clock.limit k := by
  induction n with
  | zero =>
    exact ⟨0,le_rfl,fun j hj => False.elim (Nat.not_lt_zero j hj),y,hy,rfl,
      by simp [table,bias,Histories.gain],le_rfl⟩
  | succ n ih =>
    rcases (table_mono hy (Nat.le_succ n)).eq_or_lt with he|hl
    · obtain ⟨k,hk,hmin,x,hx,hh,hb,hd⟩ := ih
      exact ⟨k,hk.trans (Nat.le_succ _),fun j hj => (hmin j hj).trans_eq he,x,hx,hh,hb.trans he,hd⟩
    have hmin : ∀ j < n+1, table j y < table (n+1) y :=
      fun j hj => (table_mono hy (Nat.le_of_lt_succ hj)).trans_lt hl
    have he := (inc_pos_iff (n := n+1) hy).mpr (sub_pos.mpr hl)
    obtain ⟨x,hw,rfl⟩ := row_exists hy he
    exact ⟨n+1, le_rfl,hmin,x,hw.1,rfl,hw.2.1,Clock.uniform hw⟩

theorem every_minimal {k n x y : ℕ} (hx : x%2=1) (hy : y%2=1)
    (hk : k ≤ n) (hxy : U^[k] x = y) (hb : bias k x = table n y)
    (hf : ∀ j<k, table j y < table n y) : dur k x ≤ Clock.limit k := by
  subst y
  by_cases h : k=0
  · subst k
    exact le_rfl
  have ha := ((Histories.actual hx k).le_table le_rfl).trans_eq rfl
  have he : bias k x = table k (U^[k] x) :=
    le_antisymm ha ((table_mono hy hk).trans_eq hb.symm)
  exact Clock.uniform ⟨hx,he,(hf _ (show k-1<k by omega)).trans_eq hb.symm⟩

lemma attain_price (hy : y%2=1) (n : ℕ) :
    ∃ k ≤ n, ∃ x, x%2=1 ∧ U^[k] x = y ∧ bias k x = table n y ∧ dur k x ≤ Clock.limit k := by
  obtain ⟨k,hk,_,h⟩ := least_attaining hy n
  exact ⟨k,hk,h⟩

end
end Slow
end Collatz.Weights
