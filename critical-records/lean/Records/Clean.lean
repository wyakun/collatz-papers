module

public import Records.BandCost

/-! A positive fraction of the ballot mass survives all exclusions, uniformly for endpoints of height at least one. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {n S L : ℕ} {y K C H : ℝ} {x : Bits S}

def clean (K y : ℝ) (L : ℕ) (x : Bits S) :=
  pinned 0 y x ∧ pot 0 tau (interior 0 S) x ≤ K ∧
  pot 0 tau (interior L S) x ≤ 1/4 ∧ ¬threats K y L x

lemma clean.cost (h : clean K y L x) : flow 0 x S ≤ gain x*K := by
  have hb := flow_bound h.1.1 tau_bounds.2.le
  rw [mul_zero,exp_zero,mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left h.2.1 (gain_pos _).le)

lemma pinned_lower (he : y = n-S*slope) (hy : 0 ≤ y)
    (hC : |(n:ℝ) - ((S:ℝ)+1)*slope| ≤ C) (hS : 32*C ≤ varBit slope * rt S) :
    y*db S/32 ≤ prob slope (pinned 0 y (S := S)) := by
  subst y
  rw [← prob_congr slope (nonnegative_iff n)]
  have h := (bridge_bounds hy hC hS).1
  rw [Collatz.Bridge.decay,← div_eq_mul_one_div,div_right_comm,div_le_iff₀ (pow_pos (rt_pos _) _)]
  linarith only [h]

lemma expensive_cost (hy : 1 ≤ y) (hH : 0 < H) (L S : ℕ) :
    prob slope (expensive 0 y tau H L (S := S)) ≤
    48*visitC tau*remainder L/H * (y*db S) := by
  have hx := markov le_rfl (by linarith : 0 ≤ 0+y) tau_bounds.1 L S H
  have hd := decay_pos S
  have hc := visitC_pos tau_bounds.1
  have hm := remainder_nn L
  rw [div_mul_eq_mul_div,le_div_iff₀ hH]
  linarith only [hx,mul_le_mul_of_nonneg_left (show 0+y+2 ≤ 3*y by linarith)
    (show 0 ≤ visitC tau*remainder L*db S by positivity)]

lemma cover₂ {A B D : Bits S → Prop} (h : ∀ x, A x → B x ∨ D x) :
    prob slope A ≤ prob slope B + prob slope D := by
  rw [prob,prob,prob,← E_add]
  apply E_mono slope_bias
  intro x
  by_cases ha : A x
  · rcases h x ha with hb|hd
    · simp only [ha,hb,ite_true]; split <;> norm_num
    simp only [ha,hd,ite_true]; split <;> norm_num
  rw [ite_eq_right ha]
  split_ifs <;> norm_num

lemma clean_cover (K y : ℝ) (L S : ℕ) :
    prob slope (pinned 0 y (S := S)) ≤ prob slope (clean K y L (S := S)) +
      (prob slope (expensive 0 y tau K 0 (S := S)) +
      (prob slope (expensive 0 y tau (1/4) L (S := S)) + prob slope (threats K y L (S := S)))) := by
  let A := expensive 0 y tau K 0 (S := S)
  let B := expensive 0 y tau (1/4) L (S := S)
  let D := threats K y L (S := S)
  have h₁ := cover₂ (A := fun x => B x ∨ D x) (B := B) (D := D) fun _ h => h
  have h₂ := cover₂ (A := fun x => A x ∨ (B x ∨ D x)) (B := A)
    (D := fun x => B x ∨ D x) fun _ h => h
  refine le_trans ?_ (add_le_add le_rfl (h₂.trans (add_le_add le_rfl h₁)))
  apply cover₂
  intro x hx
  by_cases ha : A x
  · exact .inr (.inl ha)
  by_cases hb : B x
  · exact .inr (.inr (.inl hb))
  by_cases hd : D x
  · exact .inr (.inr (.inr hd))
  exact .inl ⟨hx,le_of_not_gt fun h => ha ⟨hx,h⟩,le_of_not_gt fun h => hb ⟨hx,h⟩,hd⟩

structure Budgets (K : ℝ) (L : ℕ) : Prop where
  hp : 0 < K
  hl : 0 < L
  total : 48*visitC tau*remainder 0/K ≤ 1/128
  center : (192*visitC tau + threatC K)*remainder L ≤ 1/128

lemma budgets_exist : ∃ K L, Budgets K L := by
  let K := 128*48*visitC tau*remainder 0+1
  have hc := visitC_pos tau_bounds.1
  have hr := remainder_nn 0
  have hk : 0 < K := by unfold K; positivity
  have ht : 0 < threatC K :=
    mul_pos (mul_pos (tollC_pos hk.le) (series_pos _ rho_bounds.1 rho_bounds.2)) (by norm_num)
  have hd : 0 < 192*visitC tau + threatC K := by positivity
  obtain ⟨L,hl,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (remainder_small (show 0 < 1/128/(192*visitC tau + threatC K) by positivity))).exists
  refine ⟨K,L,hk,hl,?_,?_⟩
  · rw [div_le_iff₀ hk]
    unfold K
    linarith
  rw [mul_comm]
  exact (lt_div_iff₀ hd).mp h |>.le

theorem clean_mass (h : Budgets K L) (he : y = n-S*slope) (hy : 1 ≤ y)
    (hC : |(n:ℝ) - ((S:ℝ)+1)*slope| ≤ C) (hS : 32*C ≤ varBit slope * rt S) :
    y*db S/64 ≤ prob slope (clean K y L (S := S)) := by
  have hb : 0 ≤ y*db S := mul_nonneg (by linarith) (decay_pos _).le
  have hp := (pinned_lower he (by linarith) hC hS).trans (clean_cover K y L S)
  have h₁ := (expensive_cost hy h.hp 0 S).trans (mul_le_mul_of_nonneg_right h.total hb)
  have h₂ := expensive_cost hy (by norm_num : (0:ℝ)<1/4) L S
  have h₃ := threats_mass h.hp.le hy L S
  linarith only [hp,h₁,h₂,h₃,mul_le_mul_of_nonneg_right h.center hb]

end Band

end
end Collatz.B2
