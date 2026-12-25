module

public import Collatz.RunCost.Interval

/-!
# White points on the actual modular grid
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

open Subspace

def phase (g : Grid) (k : ℤ) (j : ℕ) := (g.num k j:ℝ)/g.A j

open Classical in
def whiteAt (g : Grid) (δ : ℝ) (k : ℤ) (j : ℕ) : Bool := decide (δ < |phase g k j|)

lemma black_small {g : Grid} {δ : ℝ} {k : ℤ} {j : ℕ} (h : whiteAt g δ k j = false) :
    |phase g k j| ≤ δ := by simpa [whiteAt] using h

lemma abs_phase (g : Grid) (k : ℤ) (j : ℕ) : |phase g k j| ≤ 1/2 := by
  have ha := (g.powers j j).pos.1
  have hb := centered_bounds ha (k * Int.gcdB (g.A j) (g.C j))
  change -(g.A j) < 2*g.num k j ∧ 2*g.num k j ≤ g.A j at hb
  have h : 2*|g.num k j| ≤ g.A j := by rw [abs_eq_max_neg]; omega
  have ha' : 0 < (g.A j:ℝ) := by exact_mod_cast ha
  rw [phase,abs_div,abs_of_pos ha',div_le_div_iff₀ ha' (by norm_num),one_mul,mul_comm]
  exact_mod_cast h

lemma ratio (g : Grid) (j : ℕ) :
    0 ≤ (g.A j:ℝ)/g.A (j+1) := by
  have ha := (g.powers j j).pos.1
  have ha' := (g.powers (j+1) j).pos.1
  positivity

theorem scaled (g : Grid) (k : ℤ) (j : ℕ) :
    (g.carry k j:ℝ) =
      g.gain j * phase g k (j+1) - ((g.A j:ℝ)/g.A (j+1))*phase g k j := by
  have ha := (g.powers j j).pos.1
  have ha' := (g.powers (j+1) j).pos.1
  unfold phase
  field_simp
  have h := congrArg (fun a : ℤ => (a:ℝ)) (g.carry_eq k j)
  push_cast at h
  linarith only [h]

structure Short (g : Grid) (n : ℕ) : Prop where
  gain : ∀ j < n, g.gain j ≤ 9
  ratio : ∀ j < n, (g.A j:ℝ)/g.A (j+1) ≤ 9

lemma scaled_bound {g : Grid} {n j : ℕ} (hs : Short g n) (hj : j < n)
    {k : ℤ} {x : ℝ} (h : |phase g k j| ≤ x) (h' : |phase g k (j+1)| ≤ x) :
    |(g.carry k j:ℝ)| ≤ 18*x := by
  have hg := g.pos j
  rw [scaled]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < (g.gain j:ℝ) by positivity),
    abs_of_nonneg (ratio g j)]
  have he : (g.gain j:ℝ) ≤ 9 := by exact_mod_cast hs.gain _ hj
  rw [show 18*x=9*x+9*x by ring]
  exact add_le_add (mul_le_mul he h' (abs_nonneg _) (by norm_num))
    (mul_le_mul (hs.ratio _ hj) h (abs_nonneg _) (by norm_num))

end

end Collatz.RunCost
