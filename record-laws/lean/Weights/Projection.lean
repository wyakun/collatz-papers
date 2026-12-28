module

public import Weights.Lift431

/-! Project competing histories from all four terminal residues to
the integer numerator dynamics. The final division by two or eight
is undone before applying the integer lifting argument. -/

@[expose] public section

namespace Collatz.Weights
namespace Slow

open Histories B2 Function Finset Clock
open scoped Classical

noncomputable section

variable {x y s n t k m a b q d r i : ℕ}

open Squares.Distances

variable {w v : ℝ}

def Projected (n x t : ℕ) (w : ℝ) : Prop :=
  ∃ b : ℕ, (119 ≤ b ∨ b=15 ∧ (dur n x+t)%9=2) ∧
    431*bias n x+Histories.gain n x*b ≤ w

lemma base_project (hp : 119 ≤ w) : Projected 0 x t w := by
  refine ⟨119,Or.inl le_rfl,?_⟩
  simpa [bias,Histories.gain] using hp

lemma whole_project (hx : x%2=1) (hm : step^[t] m = 119) (ho : m%2=1)
    (hr : 431*U^[n] x ≡ m [MOD 3^n]) :
    Projected n x t m := by
  obtain ⟨b,hb,hs,hv⟩ := lift_record hx ⟨t,hm⟩ ho hr
  have ht : step^[dur n x+t] b = 119 := by rw [add_comm,iterate_add_apply,hs,hm]
  refine ⟨b,?_,hv.le⟩
  rcases first_entry ⟨_,ht⟩ hb with rfl | h
  · exact Or.inr ⟨rfl,period_nine ht⟩
  exact Or.inl h

lemma project_add (h : Projected n x (lastGap n x+t) w)
    (he : (2:ℝ)^lastGap n x*v=3*w+431) : Projected (n+1) x t v := by
  obtain ⟨b,hb,hh⟩ := h
  refine ⟨b,by rw [after,add_assoc]; exact hb,?_⟩
  rw [bias_succ,gain_succ,up,scale]
  unfold lastGap at he
  field_simp
  linarith only [he,hh]

lemma dyadic_project (hx : x%2=1) (hm : step^[i+t] m = 119)
    (hr : 431*(2^i*U^[n+1] x) ≡ m [MOD 3^(n+1)]) (ha : i < lastGap n x) :
    Projected (n+1) x t (m/2^i) := by
  have he : 2^(lastGap n x-i)*(2^i*U^[n+1] x) = 3*U^[n] x+1 := by
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ha.le]
    exact last_eq n x
  obtain ⟨b,hb,hu,hs,ht⟩ := lift_link ⟨_,hm⟩ (Nat.sub_pos_of_lt ha) hr he
  have hp : step^[lastGap n x+t] b = 119 := by
    rw [show lastGap n x+t=i+t+(lastGap n x-i) by omega,iterate_add_apply,hs,hm]
  apply project_add (whole_project hx hp hb ht)
  have hv : (2:ℝ)^(lastGap n x-i)*m = 3*b+431 := by exact_mod_cast hu
  have hpow : (2:ℝ)^lastGap n x = 2^i * 2^(lastGap n x-i) := by
    rw [← pow_add,Nat.add_sub_of_le ha.le]
  rw [hpow,← hv]
  field_simp

lemma odd_forbidden (h : 431*(2^i*U^[n+1] x) ≡ m [MOD 3^(n+1)])
    (he : (i=1 ∧ m=511) ∨ (i=3 ∧ m=2395)) : lastGap n x ≠ 1 ∧ lastGap n x ≠ 3 := by
  have hs := h.of_dvd (show 3 ∣ 3^(n+1) from dvd_pow_self _ (by omega))
  by_contra! hh
  have hu := end_two (n := n) (x := x) (by omega)
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Nat.ModEq at hs <;>
    norm_num only at hs <;> omega

lemma half_project (hx : x%2=1) (hr : 431*(2^1*U^[n] x) ≡ 511 [MOD 3^n]) :
    Projected n x 5 (511/2) := by
  cases n with
  | zero => exact base_project (by norm_num)
  | succ n =>
    have ha := odd_forbidden hr (Or.inl ⟨rfl,rfl⟩)
    have he : 1 < lastGap n x := by have := gap_pos hx n; omega
    simpa using dyadic_project hx (t := 5) (by decide) hr he

lemma split_eighth {u v : ℕ} (he : 2^2*v = 3*u+1)
    (hr : 431*(2^3*v) ≡ 2395 [MOD 3^(n+1)]) :
    431*(2^1*u) ≡ 511 [MOD 3^n] := by
  have hs : 431*(2^3*v) = 3*(431*(2^1*u))+862 := by omega
  rw [hs,show 2395=3*511+862 by decide,pow_succ'] at hr
  exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (hr.add_right_cancel' 862)

lemma eighth_project (hx : x%2=1) (hr : 431*(2^3*U^[n] x) ≡ 2395 [MOD 3^n]) :
    Projected n x 3 (2395/8) := by
  cases n with
  | zero => exact base_project (by norm_num)
  | succ n =>
    have ha := odd_forbidden hr (Or.inr ⟨rfl,rfl⟩)
    by_cases hg : 3 < lastGap n x
    · simpa [show (2:ℝ)^3=8 by norm_num] using dyadic_project hx (t := 3) (by decide) hr hg
    have he : lastGap n x = 2 := by have := gap_pos hx n; omega
    have hh := last_eq n x
    rw [he] at hh
    apply project_add (w := 511/2)
    · rw [he]
      exact half_project hx (split_eighth hh hr)
    rw [he]
    norm_num

end
end Slow
end Collatz.Weights
