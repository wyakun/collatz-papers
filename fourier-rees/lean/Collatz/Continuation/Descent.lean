module

public import Collatz.Continuation.Transfer

/-!
# Descent of the actual endpoint on a linear time horizon

The future time j counts odd steps. The threshold is measured from
the endpoint after the initial specification. All bounds below are finite.
-/

@[expose] public section

namespace Collatz.Continuation

open Finset Function Rees GapLaw Precision Classical

noncomputable section

variable {j m y : ℕ} {η : ℝ}

def high (j y : ℕ) := (y:ℝ) ≤ (6/5:ℝ)^j * (U^[j] y:ℝ)

lemma main_term (j L : ℕ) (hl : 15*j ≤ 8*L) :
    (6/5:ℝ)^j * M j ≤ (99/100:ℝ)^j * N L := by
  simp only [N,M,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
  rw [mul_pow ((99/100:ℝ)^j) ((2:ℝ)^L),← pow_mul,← pow_mul,← pow_mul,mul_comm j 8,mul_comm L 8]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl) (by positivity))
  rw [pow_mul,pow_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

lemma offset_term (j : ℕ) :
    (6/5:ℝ)^j * M j ≤ (99/100:ℝ)^j * N j * N j := by
  simp only [N,M,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem deterministic (hj : 0 < j) (hy : y%2 = 1)
    (hn : N j ≤ y) (hl : 15*j ≤ 8 * duration (future j y)) :
    (6/5:ℝ)^j * (U^[j] y:ℝ) ≤ 2 * (99/100:ℝ)^j * y := by
  let z := future j y
  let G := ofList z
  have hp : G.Prescribed j y := (future_iff hy z).mp rfl
  have he : (N (G.E j):ℝ) * (U^[j] y:ℝ) = (M j:ℝ)*y + G.B j := by
    exact_mod_cast hp.pair (list_zero z) le_rfl
  have hb : (N j:ℝ)*G.B j ≤ (M j:ℝ)*N (G.E j) := by exact_mod_cast (G.B_small j).le
  have hm := main_term j (G.E j) (by rw [show G.E j = duration z from duration_eq hj z]; exact hl)
  have ht : (6/5:ℝ)^j * G.B j ≤ (99/100:ℝ)^j * y * N (G.E j) := by
    have hc : (N j:ℝ) ≤ y := by exact_mod_cast hn
    apply le_of_mul_le_mul_left _ (N_real j)
    calc
      _ = (6/5:ℝ)^j * ((N j:ℝ) * G.B j) := by ring
      _ ≤ (6/5:ℝ)^j * ((M j:ℝ)*N (G.E j)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (6/5:ℝ)^j * M j * N (G.E j) := (mul_assoc _ _ _).symm
      _ ≤ (99/100:ℝ)^j * N j * y * N (G.E j) :=
        mul_le_mul_of_nonneg_right ((offset_term j).trans
          (mul_le_mul_of_nonneg_left hc (by positivity))) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (N_real (G.E j))
  linarith only [congrArg (fun x : ℝ => (6/5:ℝ)^j * x) he,
    mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) y),ht]

namespace Source

variable {D : Source}

theorem at_time (h : D.Accurate m η) (hη : η ≤ 1) (hj : 0 < j) (hjm : 4*j ≤ m) :
    D.pr (high j) ≤ 4 * (997/1000:ℝ)^j := by
  have ht : (99/100:ℝ)^j ≤ (997/1000:ℝ)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  by_cases hb : 1 ≤ 2 * (99/100:ℝ)^j
  · linarith only [D.at_most_one (high j),ht,hb]
  let A := fun y => 8 * duration (future j y) ≤ 15*j
  let B := fun y => y < N j
  have hu : D.pr (high j) ≤ D.pr (fun y => A y ∨ B y) := by
    apply D.mono
    intro y hy hhi
    by_contra! he
    have h₁ : 15*j ≤ 8 * duration (future j y) := le_of_not_ge he.1
    have h₂ : N j ≤ y := le_of_not_gt he.2
    have hp : (0:ℝ) < y := by exact_mod_cast (N_pos j).trans_le h₂
    exact (not_le.mpr (mul_lt_of_lt_one_left hp (lt_of_not_ge hb)))
      (hhi.trans (deterministic hj hy h₂ h₁))
  have hv := (hu.trans (D.or_le A B)).trans
    (add_le_add (too_fast h hη hj hjm) (too_small h hη hjm))
  linarith only [hv,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num : (1/8:ℝ) ≤ 997/1000) j]

/-- Exponential control for every integer odd time between J and m/4.
The power-saving error of the residue estimate need only be at most one. -/
theorem descent (h : D.Accurate m η) (hη : η ≤ 1) (J : ℕ) (hJ : 1 ≤ J) :
    D.pr (fun y => ∃ j : ℕ, J ≤ j ∧ 4*j ≤ m ∧ high j y)
      ≤ 1400 * (997/1000:ℝ)^J := by
  let r : ℝ := 997/1000
  have hr : 0 < r := by norm_num [r]
  have hc : r < 1 := by norm_num [r]
  let S := Ico J (m/4+1)
  have he : D.pr (fun y => ∃ j : ℕ, J ≤ j ∧ 4*j ≤ m ∧ high j y)
      ≤ D.pr (fun y => ∃ j ∈ S, high j y) := by
    apply D.mono
    rintro y _ ⟨j,hj,hm,hp⟩
    exact ⟨j,mem_Ico.mpr ⟨hj,by omega⟩,hp⟩
  have hk (j) (hj : j ∈ S) : D.pr (high j) ≤ 4 * r^j := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp hj
    exact at_time h hη (hJ.trans ha) (by omega)
  refine ((he.trans (D.union _ _)).trans (sum_le_sum hk)).trans ?_
  unfold S
  rw [← mul_sum,sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← mul_sum]
  have hm := hasSum_geometric_of_lt_one hr.le hc
  have hu := (hm.summable.sum_le_tsum (range (m/4+1-J))
    (fun _ _ => pow_nonneg hr.le _)).trans hm.tsum_eq.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (pow_nonneg hr.le J)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  have h₀ : 4 * (1-r)⁻¹ ≤ (1400:ℝ) := by norm_num [r]
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h₀ (pow_nonneg hr.le J)).trans_eq (mul_comm _ _)

end Source

end

end Collatz.Continuation
