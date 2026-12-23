module

public import Collatz.SquareProfile.Mass

/-!
# Fixed valuation and excess at a moving endpoint
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t k h : ℕ}

inductive Condition
  | high
  | safe

open Condition

def event (c : Condition) {t : ℕ} : Bits t → Prop :=
  match c with
  | high => High
  | safe => Safe

def power : Condition → ℕ
  | high => 1
  | safe => 3

def profile (c : Condition) (t k h : ℕ) : ℝ :=
  match c with
  | high => density slope
  | safe => density slope * standard.flip.U (launch 2 k) * standard.U (finish t h)

lemma retained (k : ℕ) : ∀ᶠ t : ℕ in atTop, k < stop 2 t := by
  filter_upwards [eventually_ge_atTop (4*k)] with t ht
  apply (stop_iff (by decide : 0 < 2)).mpr
  have hh : (4:ℝ)*k ≤ t := by exact_mod_cast ht
  have : (2:ℝ)*k < bar t := by
    nlinarith [bar_gt t,slope_bounds.1,Nat.cast_nonneg (α := ℝ) t]
  exact_mod_cast this

lemma free_grows (k : ℕ) : Tendsto (free 2 k) atTop atTop :=
  sub_grows (2*k+zeros 2)

lemma eventually_fitted (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, 2*k + zeros 2 + free 2 k t = t := by
  filter_upwards [eventually_ge_atTop 24,retained k] with t ht hk
  exact (fitted (by decide) (large_square ht) hk).1

lemma high_limit (k h : ℕ) :
    Tendsto (fun t : ℕ => rt (free 2 k t) * mass slope 2 k t h High - density slope)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hu := local_limit regular_standard ((h:ℝ)+1+|launch 2 k|) he
  filter_upwards [(free_grows k).eventually hu,eventually_fitted k] with t ht hf
  rw [Real.dist_eq,sub_zero,high_atom hf]
  apply ht _ (compatible hf h)
  apply (abs_sub _ _).trans
  rw [abs_of_pos (finish_pos t h)]
  exact add_le_add (finish_le t h) le_rfl

lemma safe_limit (k h : ℕ) :
    Tendsto (fun t : ℕ => rt (free 2 k t)^3 * mass slope 2 k t h Safe -
      profile safe t k h) atTop (𝓝 0) := by
  let A := (h:ℝ)+1+|launch 2 k|
  have ha : 0 ≤ A := by unfold A; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hu : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, b ≤ A ∧ standard.Compatible n (b-launch 2 k) →
      |rt n^3 * standard.kernel slope n (launch 2 k) b -
        density slope * standard.flip.U (launch 2 k) * standard.U b| < ε := by
    apply uniformize _ _ _ he
    intro n b hn hb
    exact bridge_rt (a := fun _ => launch 2 k) (b := b) regular_standard ha hn
      (fun _ => (le_abs_self _).trans (le_add_of_nonneg_left (by positivity)))
      (fun i => (hb i).1) (fun i => (hb i).2)
  filter_upwards [(free_grows k).eventually hu,eventually_fitted k] with t ht hf
  rw [Real.dist_eq,sub_zero,safe_kernel hf]
  exact ht _ ⟨(finish_le t h).trans (le_add_of_nonneg_right (abs_nonneg _)),compatible hf h⟩

theorem local_profile (c : Condition) (k h : ℕ) :
    Tendsto (fun t : ℕ => rt (free 2 k t)^power c * mass slope 2 k t h (event c) -
      profile c t k h) atTop (𝓝 0) := by
  cases c with
  | high => simpa only [power,pow_one,event,profile] using high_limit k h
  | safe => exact safe_limit k h

end

end Collatz.SquareProfile
