module
public import Crossings.Applications.Last
public import Crossings.Applications.ProductGap
public import Crossings.Finite.Criterion

/-! The moving scales, three clocks and cycle applications. -/
@[expose] public section
noncomputable section
namespace Crossings.Finite
open Filter Arithmetic External Geometry Real MeasureTheory

open scoped Topology
variable {U : Ultrafilter ℕ}

variable (st : Schlickewei) (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)
include st np


open Finset
variable {k : ℕ} {x N : ℕ → ℕ} {β : ℕ → ℝ} {ε τ : ℝ}

/-- The bound holds for every sample between the odd-odd starts and all inputs. -/
theorem sample_between
    (h : DistinctWindows x N) (t : Tendsto β atTop (𝓝 0)) (p : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format) (D : ℕ → Finset ℕ)
    (sub : ∀ᶠ j in atTop, runs (x j) (N j) ⊆ D j ∧ D j ⊆ range (N j)) :
    (gamma^k)⁻¹ ≤ liminf (fun j => shortcutShare k s C (x j) (N j) (D j) (β j)) atTop :=
  PointLaw.shortcycles (Window.pointLaw st np) h t p hk s C D sub

/-- Theorem 5.2 for all inputs, odd inputs and consecutive odd inputs. -/
theorem moving_scales
    (h : DistinctWindows x N) (t : Tendsto β atTop (𝓝 0)) (p : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format) :
    (gamma^k)⁻¹ ≤ liminf (fun j => allShare k s C (x j) (N j) (β j)) atTop ∧
    (gamma^k)⁻¹ ≤ liminf (fun j => oddShare k s C (x j) (N j) (β j)) atTop ∧
    (gamma^k)⁻¹ ≤ liminf (fun j =>
      shortcutShare k s C (x j) (N j) (runs (x j) (N j)) (β j)) atTop :=
  PointLaw.three_samples (Window.pointLaw st np) h t p hk s C

/-- Corollary 5.3 with the permitted enlargement. -/
theorem enlarged_records (hk : 0 < k) (s : ℕ) (C : Format)
    (tp : 0 < τ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ N₀ : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      RecordsBound k s C τ β N₀ :=
  PointLaw.records_bound (Window.pointLaw st np) hk s C tp

/-- Corollary 5.4, simultaneous estimates with arbitrary slack. -/
theorem three_clocks
    (h : DistinctWindows x N) (t : Tendsto β atTop (𝓝 0)) (p : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format) (tp : 0 < τ) :
    ∀ᶠ j in atTop, ThreeClocks k s C (x j) (N j) (β j) τ :=
  PointLaw.three_clocks (Window.pointLaw st np) h t p hk s C tp

/-- The exact two limiting constants under the terminal condition. -/
theorem terminal_clocks
    (h : DistinctWindows x N) (t : Tendsto β atTop (𝓝 0)) (p : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format)
    (terminal : Tendsto (fun j => levelAt (x j) (N j) / N j) atTop (𝓝 0)) :
    gamma/(2*gamma-1) ≤
      liminf (fun j => root k (maximumShare k s C (x j) (N j) (β j))) atTop ∧
    1 - 2*(gamma-1)/(gamma*(gamma+1)) ≤
      liminf (fun j => root k (ordinaryShare k s C (x j) (N j) (β j))) atTop :=
  PointLaw.terminal_clocks (Window.pointLaw st np) h t p hk s C terminal

/-- Simultaneous estimates on every sequence of primitive cycles read from their minima. -/
theorem primitive_cycles
    {x N : ℕ → ℕ} (long : Tendsto N atTop atTop)
    (cycle : ∀ᶠ j in atTop, MinCycle (x j) (N j))
    (t : Tendsto β atTop (𝓝 0)) (bp : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format) :
    (gamma^k)⁻¹ ≤ liminf (fun j => allShare k s C (x j) (N j) (β j)) atTop ∧
    (gamma^k)⁻¹ ≤ liminf (fun j => oddShare k s C (x j) (N j) (β j)) atTop ∧
    (gamma^k)⁻¹ ≤ liminf (fun j =>
      shortcutShare k s C (x j) (N j) (runs (x j) (N j)) (β j)) atTop ∧
    gamma/(2*gamma-1) ≤
      liminf (fun j => root k (maximumShare k s C (x j) (N j) (β j))) atTop ∧
    1 - 2*(gamma-1)/(gamma*(gamma+1)) ≤
      liminf (fun j => root k (ordinaryShare k s C (x j) (N j) (β j))) atTop :=
  PointLaw.primitive_cycles (Window.pointLaw st np) (cycle_gap st) long cycle t bp hk s C

/-- The upper bound for descriptions on long cycles. -/
theorem few_described
    (s : ℕ) (C : Format) (ep : 0 < ε) :
    ∃ M : ℕ, ∀ {x N : ℕ}, MinCycle x N → M ≤ N →
      ∀ B : Finset ℂ, B.card ≤ s →
      ((descriptions C B x N).card:ℝ) < (1-gamma⁻¹+ε) * (odds x N).card :=
  PointLaw.few_described (Window.pointLaw st np) (cycle_gap st) s C ep

/-- Finiteness of primitive cycles as a description criterion. -/
theorem cycle_criterion :
    minima.Finite ↔ ∃ (C : Format) (B : Finset ℂ),
      ∀ {x N}, MinCycle x N → ∀ i ∈ odds x N, Described C B x i :=
  PointLaw.cycle_criterion (Window.pointLaw st np) (cycle_gap st)

/-- Corollary 5.3 for the set of all last crossing dates itself. -/
theorem all_records (hk : 0 < k) (s : ℕ) (C : Format) (tp : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℕ, 0 < x → ∀ B : Finset ℂ, B.card ≤ s →
      (gamma^k)⁻¹ * (max ((records x N).card - bitMin x N - τ*N) 0)^k ≤
        scaledCount k C B (shortcut x) N (records x N) δ := by
  obtain ⟨δ,p,N₀,bound⟩ := enlarged_records st np hk s C tp
  exact ⟨δ,p,N₀,fun N hn x hx B hB =>
    bound δ p.le le_rfl hx hn (records_enlarged x N p.le) hB⟩

end Crossings.Finite
