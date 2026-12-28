module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Inequalities for heights measured in bits. -/
public section
namespace Crossings

/-- Proposition 4.3 in bit units. L is the selected time, T the whole
time, U the final 2-adic value, V the initial one. C is an upper
bound on the error cost, A the initial height, D the unselected gains. -/
theorem pack_cancel (L T U V W C A D : ℝ)
    (h : T + U - V ≤ W + C) (hy : V + W ≤ A)
    (hc : C ≤ T - L + D) : L + U ≤ A + D := by
  linarith

/-- Retain the even steps in the total cost of the chosen intervals.
In bits, L is their length in time, O the odd count, B their total rise,
A the lower endpoint and H the upper endpoint. -/
theorem even_gain (γ L O B A H : ℝ) (hγ' : 1 ≤ γ)
    (gain : B = γ * O - L) (budget : L + B ≤ H) :
    H / γ - A + (L - O) ≤ H - A - B := by
  have hγ : 0 < γ := by linarith
  suffices H / γ ≤ H - B - L + O by linarith
  rw [div_le_iff₀ hγ]
  nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ γ from hγ')) (sub_nonneg.mpr budget)]

/-- The speed improvement, including the endpoint of full retention.
S is the maximal number of bits gained per step plus one. -/
theorem speed_gain (S L B A H : ℝ) (hs : 1 ≤ S)
    (gain : B ≤ (S - 1) * L) (budget : L + B ≤ H) :
    H / S - A ≤ H - A - B := by
  have hp : 0 < S := by linarith
  suffices H / S ≤ H - B by linarith
  rw [div_le_iff₀ hp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr budget)]

/-- Keeping both discard counts at once, allowing a finite slack. -/
theorem clock_trade (g b a r Q R ε : ℝ) (hg : 0 ≤ g)
    (h : b + g*r ≤ g*R + ε) (hs : a - r ≤ Q - R) :
    b + g*a ≤ g*Q + ε := by
  nlinarith [mul_le_mul_of_nonneg_left hs hg]

/-- A bound for the better clock in the finite count formulation. -/
theorem better_clock (g b a N Q ε : ℝ) (hg : 0 ≤ g)
    (hn : 0 < N) (hq : 0 < Q) (h : b + g*a ≤ g*Q + ε) :
    (N - ε) / (N + g*Q) ≤ max ((N-b)/N) ((Q-a)/Q) := by
  let m := max ((N-b)/N) ((Q-a)/Q)
  have hl : N - b ≤ m * N := (div_le_iff₀ hn).mp (le_max_left _ _)
  have hr : Q - a ≤ m * Q := (div_le_iff₀ hq).mp (le_max_right _ _)
  change (N - ε) / (N + g*Q) ≤ m
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hn (mul_nonneg hg hq.le))]
  linarith [mul_le_mul_of_nonneg_left hr hg]

/-- Ordinary inputs include one attachment per odd input. -/
theorem ordinary_clock (g b a Q ε : ℝ) (hg : g ≤ 1)
    (hab : a ≤ b) (h : b + g*a ≤ g*Q + ε) :
    (1+g)*(b+a) ≤ 2*(g*Q + ε) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hab)]
end Crossings
