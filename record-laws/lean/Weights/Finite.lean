module

public import Weights.Numbers

/-! An intermediate interface derived from the bounded integer input in Arithmetic and Checks. All entries are natural numbers and all comparisons are on integers or exact rationals. Only the indicated bounded index sets are read. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
namespace Grid

def mod12 : ℕ := 3^12
def mesh (i : ℕ) : ℕ := (128 + i % 128) * 2^(i/128)
def t (i : ℕ) : ℚ := mesh i / 512
def ceiling (i a : ℕ) : ℚ := (3*t i+1)/(2:ℚ)^a
def cutoff : ℕ := 2^44
def V (v : ℕ → ℕ → ℕ) (i y : ℕ) : ℚ := (v i (y%mod12):ℚ)/val
def unit (r : ℕ) := r < mod12 ∧ r%3 ≠ 0
def cell (i : ℕ) := 0 < i ∧ i ≤ 1152
def target (r k : ℕ) := half^[k] (child r true)

structure Data where
  lower : ℕ → ℕ → ℕ
  v : ℕ → ℕ → ℕ
  edge : ℕ → ℕ → ℕ → ℕ
  mul : ℕ → ℕ → ℕ
  tail : ℕ → ℕ

/-- The inequalities are unchanged if arbitrary entries outside the finite ranges are changed.
The optional predecessor witness only needs to give a lower bound. -/
structure Valid (d : Data) : Prop where
  zero : d.lower 0 0 = 0
  pred : ∀ n < 13, ∀ y < 3^(n+1), d.lower (n+1) y = 0 ∨
    ∃ a, 0 < a ∧ a ≤ n+3 ∧ 2^a*y%3 = 1 ∧
    2^a*d.lower (n+1) y ≤ cutoff + 3*d.lower n (((2^a*y-1)/3) % 3^n)
  size : ∀ i, cell i → ∀ r, unit r → 0 < d.v i r ∧ d.v i r < 3*val
  coeff : ∀ i, cell i → ∀ k < 10,
    ((pu:ℚ)/den * ((gu:ℚ)/den)^k)^84 * (1+1/(3*t (i-1)))^41 ≤
      ((d.mul i k:ℚ)/den)^84
  low : ∀ i, cell i → ∀ r, unit r → ∀ k < 10,
    (d.lower 13 (target r k):ℚ)/cutoff < ceiling i (k+1) →
    ∀ j, cell j → t (j-1) < ceiling i (k+1) → ceiling (i-1) (k+1) < t j →
      d.v j (target r k % mod12) ≤ d.edge i r k
  high : ∀ i, cell i → ∀ r, unit r → ∀ k < 10,
    (d.lower 13 (target r k):ℚ)/cutoff < ceiling i (k+1) →
    128 < ceiling i (k+1) →
      1-(8/25)/ceiling i (k+1) ≤ (d.edge i r k:ℚ)/val
  gap : ∀ i, cell i → ∀ r, unit r →
    ∑ k ∈ range 10, d.mul i k * d.edge i r k < den * d.v i r
  powers : ∀ k < 9, ((gu:ℚ)/den)^k ≤ (d.tail k:ℚ)/den
  cap : ∀ i, 1024 < i → i ≤ 1152 → ∀ r, unit r →
    ∑ k ∈ range 9, ((d.tail k:ℚ)/den) * V d.v (i-k*128) (half^[k] r) ≤
      (rhoN:ℚ)/den - (29/25)/t (i-1)

lemma cutoff_pos : (0:ℝ) < cutoff := by norm_num [cutoff]

theorem lower_bound {d : Data} (h : Valid d) {n : ℕ} (hn : n ≤ 13) {y : ℕ}
    (hy : y < 3^n) : (d.lower n y:ℝ)/cutoff ≤ table n y := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero] at hy
    rw [Nat.eq_zero_of_le_zero (by omega : y ≤ 0),h.zero]
    simp [table]
  | succ n ih =>
    rcases h.pred n (by omega) y hy with he|⟨a,ha,hb,hl,hp⟩
    · rw [he,Nat.cast_zero,zero_div]
      exact table_nn _ _
    refine le_trans ?_ (entry_le hb y)
    rw [entry,ite_eq_left (show legal y a from ⟨ha,hl⟩),up]
    have hz : 0 < 3^n := by positivity
    have e := ih (by omega) (Nat.mod_lt (prev y a) hz)
    rw [table_period (show prev y a % 3^n ≡ prev y a [MOD 3^n] by
      simp [Nat.ModEq])] at e
    have hu : (2:ℝ)^a*d.lower (n+1) y ≤ cutoff+3*(d.lower n (prev y a % 3^n):ℝ) := by
      unfold prev
      exact_mod_cast hp
    have hc := cutoff_pos
    rw [div_le_iff₀ hc] at e
    rw [div_le_div_iff₀ hc (by positivity)]
    linarith only [hu,e]

end Grid

end
end Collatz.Weights
