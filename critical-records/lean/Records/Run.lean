module

public import Records.State
public import Collatz.Rates.Slope

/-! Equal parity runs with a fixed integer state at the beginning.
The congruence is compared across two possible witnesses, so that
the constant term cancels before any division is made. -/

@[expose] public section

namespace Collatz.B2.State

open Rates Finset Classical

noncomputable section

variable {i j x y z b : ℕ} {s : State}

theorem diagonal (h : bits x b = bits z b) (h₁ : x-z < 2^b)
    (h₂ : z-x < 2^b) : x = z := by
  have e := (bits_iff _ _ _).mp h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hx|hx
  · exact (Nat.not_le_of_lt h₂) (Nat.le_of_dvd (by omega) e.dvd')
  exact (Nat.not_le_of_lt h₁) (Nat.le_of_dvd (by omega) e.symm.dvd')

def allowed (s : State) (w : Bits b) : Prop :=
  ∃ x z, s.holds x z ∧ bits x b = w ∧ bits z b = w

lemma reduce (h : j ≤ i)
    (he : 3^i*x+3^j*y ≡ 3^i*y+3^j*x [MOD 2^b]) :
    (3^(i-j)-1)*x ≡ (3^(i-j)-1)*y [MOD 2^b] := by
  let c := 3^(i-j)-1
  have hl (x y : ℕ) : 3^i*x+3^j*y = 3^j*(c*x+(x+y)) := by
    have ht : 3^i = 3^j*(c+1) := by
      have hp : 0 < 3^(i-j) := by positivity
      rw [show c+1=3^(i-j) by unfold c; omega,← pow_add, Nat.add_sub_of_le h]
    rw [ht]
    ring
  rw [hl x y,hl y x,Nat.add_comm y x] at he
  have hc : Nat.Coprime (2^b) (3^j) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  exact (Nat.ModEq.cancel_left_of_coprime hc he).add_right_cancel' _

def distance (s : State) := max s.i s.j - min s.i s.j

theorem collision (hx : s.allowed (bits x b)) (hy : s.allowed (bits y b)) :
    (3^s.distance-1)*x ≡ (3^s.distance-1)*y [MOD 2^b] := by
  obtain ⟨x',z,h₁,h₂,h₃⟩ := hx
  obtain ⟨y',t,h₄,h₅,h₆⟩ := hy
  have e : 3^s.i*z + 3^s.j*y' = 3^s.i*t + 3^s.j*x' := by
    unfold holds at h₁ h₄
    zify
    linarith only [h₁,h₄]
  have h : 3^s.i*x+3^s.j*y ≡ 3^s.i*y+3^s.j*x [MOD 2^b] := by
    have a := (((bits_iff _ _ _).mp h₃).mul_left (3^s.i)).add
      (((bits_iff _ _ _).mp h₅).mul_left (3^s.j))
    have c := (((bits_iff _ _ _).mp h₆).mul_left (3^s.i)).add
      (((bits_iff _ _ _).mp h₂).mul_left (3^s.j))
    rw [e] at a
    exact a.symm.trans c
  unfold distance
  rcases le_total s.j s.i with hi|hi
  · rw [max_eq_left hi,min_eq_right hi]
    exact reduce hi h
  rw [max_eq_right hi,min_eq_left hi]
  rw [Nat.add_comm,Nat.add_comm (3^s.i*y)] at h
  exact reduce hi h.symm

def rep (w : Bits b) : Fin (2^b) := (Equiv.ofBijective _ (parity_bijective b)).symm w

lemma rep_bits (w : Bits b) : bits (rep w).val b = w :=
  (Equiv.ofBijective _ (parity_bijective b)).apply_symm_apply w

/-- At most 3^distance - 1 different words can occur. -/
theorem allowed_card (hs : s.i ≠ s.j) (b : ℕ) :
    (univ.filter (s.allowed (b := b))).card ≤ 3^s.distance-1 := by
  let c := 3^s.distance-1
  have hd : 0 < s.distance := by unfold distance; omega
  have hp : 0 < c := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hd.ne')
  let f (w : Bits b) := (c*(rep w).val) / (2^b)
  change _ ≤ c
  rw [← card_range c]
  apply card_le_card_of_injOn f
  · intro u _
    apply mem_range.mpr
    unfold f
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.mul_lt_mul_of_pos_left (rep u).isLt hp
  intro u hu v hv he
  have h : c*(rep u).val ≡ c*(rep v).val [MOD 2^b] :=
    collision (s := s) (by rw [rep_bits]; exact (mem_filter.mp hu).2)
      (by rw [rep_bits]; exact (mem_filter.mp hv).2)
  have hm : c*(rep u).val = c*(rep v).val := by
    have hm := Nat.mod_add_div (c*(rep u).val) (2^b)
    rw [show c*(rep u).val % 2^b = c*(rep v).val % 2^b from h,
      show c*(rep u).val / 2^b = c*(rep v).val / 2^b from he] at hm
    exact hm.symm.trans (Nat.mod_add_div _ _)
  rw [← rep_bits u,← rep_bits v,Nat.eq_of_mul_eq_mul_left hp hm]

theorem run_cost (hs : s.i ≠ s.j) (b : ℕ) :
    prob slope (s.allowed (b := b)) ≤ ((3^s.distance-1 : ℕ):ℝ) * slope^b := by
  rw [prob_sum,← sum_filter]
  apply le_trans (b := ∑ _w ∈ univ.filter (s.allowed (b := b)), slope^b)
  · apply sum_le_sum
    intro w _
    unfold wt
    have hl : 1-slope ≤ slope := by linarith [slope_bounds.1]
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ slope_bias.compl.1.le hl _) (pow_nonneg slope_bias.1.le _))
    rw [← pow_add,Nat.add_sub_of_le (count_le w)]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast allowed_card hs b)
    (pow_nonneg slope_bias.1.le _)

end
end Collatz.B2.State
