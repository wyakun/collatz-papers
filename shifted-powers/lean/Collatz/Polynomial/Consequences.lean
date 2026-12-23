module

public import Collatz.Polynomial.Shifts
public import Collatz.Polynomial.Main
public import Collatz.Fluctuations.Parameters

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate


variable {p : ℤ[X]} {d : ℕ} {b : R → ℝ}

theorem survival_positive (hp : Starts p) (hr : (regularSet (lift2 p)).Nonempty) :
    ∀ᶠ t in atTop, 0 < actual p safe t := by
  have h := regular_heavy (lt_add_one (rate 2)) hr
  unfold Heavy at h
  filter_upwards [hp.transfer,h.eventually (eventually_gt_atTop 0)] with t ht hh
  rw [ht safe]
  exact pos_of_mul_pos_right hh (exp_pos _).le

/-- Equality at the critical threshold without any strict improvement fixes
the exponent, with no claim about a subexponential factor. -/
theorem boundary_rate (hp : Starts p) (hr : (regularSet (lift2 p)).Nonempty)
    (hb : Frequencies (lift2 p) b)
    (hs : ∀ a ∈ active (lift2 p), threshold (b a) ≤ kappa (lift2 p) a) :
    Tendsto (fun t : ℕ => -log (actual p safe t) / t) atTop (𝓝 (rate 2)) := by
  have he : opt (lift2 p) b = rate 2 := le_antisymm (opt_le_regular hp.nonconstant _)
    (le_of_not_gt (fun h => by
      obtain ⟨a,ha,hl⟩ := (strict_improvement hp.nonconstant hb).mp h
      exact hl.not_ge (hs _ ha)))
  rw [← he]
  exact poly_rate hp hr hb

theorem share_at_slope {q : ℝ} (hq : q < slope) : share slope q = 1 :=
  div_self (sub_pos.mpr hq).ne'

theorem power_optimizer (hd : 3 ≤ d) :
    IsLeast (values 1 (log 2 / d)) (rate d) ∧
      costAt 1 (log 2 / d) (Fluctuations.center (qd d)) = rate d :=
  power_cost hd

lemma one_active (hd : 2 ≤ d) : active (lift2 (shifted d 1)) = {0} := by
  ext a
  simp only [active,Set.mem_ofPred_eq,shifted_critical hd,Set.mem_singleton_iff]
  exact and_iff_left_of_imp (fun hx => by
    rw [hx,shifted_eval hd,Nat.cast_one]
    exact good_minus_one)

theorem power_rate (hd : 2 ≤ d) : opt (lift2 (shifted d 1)) (fun _ => 1) = rate d := by
  have he : sInf (values 1 (log 2 / (d:ℝ))) = rate d := by
    rcases hd.eq_or_lt with h|h
    · subst d
      exact (regular_minimum slope_bias.2.le
        (by simpa using threshold_square.le : threshold 1 ≤ log 2 / ((2:ℕ):ℝ))).csInf_eq
    exact (power_optimizer h).1.csInf_eq
  have hle : rate d ≤ rate 2 := by
    rcases hd.eq_or_lt with h|h
    · rw [h]
    exact (Rates.gap h).2.le
  simp only [opt,criticalCosts,one_active hd,Set.image_singleton,value,kappa,shifted_mult hd,
    he,csInf_pair,inf_eq_right.mpr hle]

/-- The general theorem recovers both rates directly, with different sets
of admissible critical points and the same frequency at the critical values. -/
theorem two_shifts (hd : 2 ≤ d) :
    Tendsto (fun t : ℕ => -log (survival d t) / t) atTop (𝓝 (rate d)) ∧
    Tendsto (fun t : ℕ => -log (surviveTwo d t) / t) atTop (𝓝 (rate 2)) := by
  have h : Frequencies (lift2 (shifted d 1)) (fun _ => 1) := by
    intro a ha
    rw [one_active hd,Set.mem_singleton_iff] at ha
    rw [ha,shifted_eval hd,Nat.cast_one]
    exact freq_minus_one
  have h₁ := poly_rate (shifted_starts hd 1) (shifted_one_regular hd) h
  rw [(shifted_one d).1,power_rate hd] at h₁
  have h₂ := boundary_rate (shifted_starts hd 2) (shifted_two_regular hd)
    (b := fun _ => 1) (by simp [Frequencies,shifted_two_inactive hd])
    (by simp [shifted_two_inactive hd])
  rw [(shifted_two d).1] at h₂
  exact ⟨h₁,h₂⟩

end

end Collatz.Local
