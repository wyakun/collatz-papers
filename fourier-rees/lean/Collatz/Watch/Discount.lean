module

public import Collatz.Watch.TailBound
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Strict contraction by reducing the charge
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

variable {p β a C q : ℝ}

lemma scale_down (hβ : 0 < β) (hq : 0 ≤ q) (hu : q ≤ 1) (a : ℝ)
    (H : ℕ) (k : ℤ) (g : Grid) :
    initial β (q*a) H k g ≤ exp (-β) + q * initial β a H k g := by
  by_cases he : cut g k H < 2*H
  · let z := -β*(seen g k (length (cut g k H)):ℝ)
    let t := 2*a*fee (cut g k H)
    have hm : z ≤ -β := by
      have hh : (1:ℝ) ≤ seen g k (length (cut g k H)) := by exact_mod_cast seen_pos he
      unfold z
      nlinarith
    have h := convexOn_exp.2 (Set.mem_univ z) (Set.mem_univ (z+t)) (sub_nonneg.mpr hu) hq
      (by ring)
    simp only [smul_eq_mul] at h
    simp only [initial,ite_eq_left he]
    rw [show 2*(q*a)*fee (cut g k H) = q*t by unfold t; ring]
    change exp (z+q*t) ≤ exp (-β) + q*exp (z+t)
    rw [show z+q*t = (1-q)*z+q*(z+t) by ring]
    exact h.trans (add_le_add (le_trans
      (mul_le_of_le_one_left (exp_pos z).le (by linarith)) (exp_le_exp.mpr hm)) le_rfl)
  simp only [initial,ite_eq_right he,mul_zero,add_zero]
  exact (exp_pos _).le

theorem InitialBound.shrink (h : InitialBound p β a C) (hβ : 0 < β) (hp : Bias p)
    (hq : 0 ≤ q) (hu : q ≤ 1) :
    InitialBound p β (q*a) (exp (-β)+q*C) := by
  intro H D ht n hn u e k
  apply (E_mono hp (fun x => scale_down hβ hq hu a H k (grid u e x))).trans
  rw [E_add,E_const,E_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h H D ht n hn u e k) hq)

lemma strict_factor (hβ : 0 < β) (hC : 0 < C) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ exp (-β) + q*C < 1 := by
  have h : 0 < 1-exp (-β) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hh := exp_pos (-β)
  refine ⟨(1-exp (-β))/(C+1),by positivity,?_,?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  rw [div_mul_eq_mul_div,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
  linarith

end

end Collatz.Watch
