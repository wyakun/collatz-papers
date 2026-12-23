module

public import Collatz.Fluctuations.Density
public import Collatz.Fluctuations.Local
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Lattice masses as densities on half-open intervals
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

open MeasureTheory

/-- Left endpoint of the bin belonging to index k. -/
def node (c s : ℝ) (k : ℕ) := ((k:ℝ)-c)/s

def readout (c s x : ℝ) := ⌊c+s*x⌋₊

def hist (c s : ℝ) (a : ℕ → ℝ) (x : ℝ) :=
  if 0 ≤ c+s*x then s*a (readout c s x) else 0

def bin (c s : ℝ) (a : ℕ → ℝ) (k : ℕ) :=
  (Set.Ico (node c s k) (node c s (k+1))).indicator (fun _ => s*a k)

variable {s c x : ℝ} {a : ℕ → ℝ}

lemma node_bounds (hs : 0 < s) (k : ℕ) :
    x ∈ Set.Ico (node c s k) (node c s (k+1)) ↔
      0 ≤ c+s*x ∧ readout c s x = k := by
  rw [Set.mem_Ico,node,node,Nat.cast_add,Nat.cast_one,div_le_iff₀ hs,lt_div_iff₀ hs]
  constructor
  · rintro ⟨h,h'⟩
    have hn : 0 ≤ c+s*x := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨hn,(Nat.floor_eq_iff hn).mpr ⟨by linarith,by linarith⟩⟩
  rintro ⟨hn,hm⟩
  obtain ⟨hl,hu⟩ := (Nat.floor_eq_iff hn).mp hm
  constructor <;> linarith

lemma hist_eq (hs : 0 < s) (a : ℕ → ℝ) (c x : ℝ) :
    hist c s a x = ∑' k, bin c s a k x := by
  rw [tsum_eq_single (readout c s x)]
  · simp [bin,Set.indicator,hist,node_bounds hs]
  intro k h
  simp [bin,Set.indicator,node_bounds hs,Ne.symm h]

lemma hist_meas (a : ℕ → ℝ) (c s : ℝ) : Measurable (hist c s a) := by
  have h : Measurable a := measurable_of_countable _
  unfold hist readout
  apply Measurable.ite (measurableSet_le measurable_const (by fun_prop))
  · exact measurable_const.mul (h.comp (Measurable.nat_floor (by fun_prop)))
  exact measurable_const

lemma hist_nn (hs : 0 < s) (ha : ∀ k, 0 ≤ a k) (c x : ℝ) :
    0 ≤ hist c s a x := by
  unfold hist
  split
  · exact mul_nonneg hs.le (ha _)
  exact le_rfl

lemma hist_norm (hs : 0 < s) (a b : ℕ → ℝ) (c x : ℝ) :
    hist c s (fun k => |a k-b k|) x = |hist c s a x-hist c s b x| := by
  unfold hist
  split <;> simp [← mul_sub,abs_mul,abs_of_pos hs]

end

end Collatz.Fluctuations
