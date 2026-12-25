module

public import Collatz.GapLaw.Average
public import Collatz.Rees.RawBound
public import Collatz.Rees.ProjectionBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Analytic hypotheses for the relative residue laws
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

def δ : ℝ := 1/100000

def R₀ : ℕ := 400000

def D₀ : ℝ := (((R₀+1)*R₀/2:ℕ):ℝ)

theorem δ_pos : 0 < δ := by norm_num [δ]

theorem δ_lt : δ < 1/2 := by norm_num [δ]

lemma R_pos : 0 < R₀ := by unfold R₀; decide

lemma R_enough : 1/(R₀+1:ℝ) ≤ δ := by norm_num [R₀,δ]

lemma D_pos : 0 < D₀ := by norm_num [D₀,R₀]

def cutoff (v : ℝ) (s : ℕ) := ⌊radius v s⌋₊+1

def Fits (v : ℝ) (s h p : ℕ) := (K h p:ℝ) ≤ radius v s

lemma fits_iff (v : ℝ) (s h p : ℕ) : Fits v s h p ↔ logb 2 (K h p) ≤ v*s := by
  rw [Fits,radius_eq,logb_le_iff_le_rpow (by norm_num) (K_real _ _)]

def SumBound {s : ℕ} (hs : 0 < s) (n h p : ℕ) (v γ b : ℝ) : Prop :=
  ∃ J, DisjointPairs (s+n) J ∧
    positive hs (Nat.le_add_right s n) J h p (cutoff v s) δ γ ≤ b

/-- Only the mixed, white part of the positive estimate is needed
after handling the characters of bounded order separately. -/
def Exchange : Prop :=
  ∀ u A γ : ℝ, 0 < u → 0 < A → 0 < γ →
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (n : ℕ), u*s ≤ n →
        ∀ h p, Fits v s h p → SumBound hs n h p v γ (C * loss A s)

/-- The fixed-total estimate for nonzero characters with period
bounded by R₀. All other periods will be handled by Exchange. -/
def BriefEstimate : Prop :=
  ∀ u A : ℝ, 0 < u → 0 < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (n : ℕ), u*s ≤ n →
        ∀ h p, ∀ i ∈ nonzero h p, Brief (s+n) s h p R₀ i →
          ‖coeff hs n h p i‖ ≤ C * loss A s

end

end Collatz.Precision
