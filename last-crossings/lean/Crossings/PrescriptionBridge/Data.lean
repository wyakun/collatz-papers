module
public import Crossings.Normalization
public import Crossings.Orbit.Shadow

/-! Data for Theorem 6.4. The integer windows and their block schedule
are fixed before the ultrafilter is chosen. -/
@[expose] public section
noncomputable section
namespace Crossings.PrescriptionBridge
open Function Filter Set Geometry MeasureTheory
open scoped Topology

abbrev Orbit (U : Ultrafilter ℕ) (l : ℕ) (x : ℕ → ℕ) :=
  Window U (Finite.size (duration l)) (duration l) x

structure Realized (x : ℕ → ℕ) (l m : ℕ) (Z : Set ℝ) : Prop where
  size : ∀ n, 2^(duration l n) ≤ x n ∧ x n < 2^(duration l n + 1)
  uses : Uses x Z l m
  counts : ∀ n j, j < 4^n → ones (word l (step^[l*j] (x n))) = m
  profile : Profile x l m

variable {x : ℕ → ℕ} {l m : ℕ} {F Z : Set ℝ} {U : Ultrafilter ℕ}

structure Exact (W : Orbit U l x) (m : ℕ) (F : Set ℝ) : Prop where
  start : W.p₀ = Real.log 2
  low : W.h₀ = Real.log 2
  terminal : W.θ = (1 + velocity l m) * Real.log 2
  affine : ∀ t ∈ Icc (0:ℝ) 1, W.p t = level l m t
  band : W.band = level l m '' Ioo 0 1
  inverse : ∀ t ∈ Ioo (0:ℝ) 1, W.q (level l m t) = t
  continuous : ∀ h ∈ W.band, ContinuousAt W.q h
  dates : ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop,
    |(W.I (level l m t) n:ℝ) - t * duration l n| ≤ (2*l+2+velocity l m)/velocity l m
  survives : W.G W.Shadow = level l m '' F

def initialClosed (z : ℝ) : Set ℝ := if z = 0 then ∅ else Icc 0 z

structure Initial (x : ℕ → ℕ) (l m : ℕ) (z : ℝ) : Prop
    extends Realized x l m (initialClosed z) where
  positive : 0 < l
  rises : 0 < velocity l m
  lower : 2 ≤ m
  upper : m < l
  tail : ∀ n, ∃ j ≤ 4^n,
    z * duration l n ≤ (l*j:ℕ) ∧ ((l*j:ℕ):ℝ) ≤ z * duration l n + l ∧
    ∀ k, j ≤ k → k < 4^n → word l (step^[l*k] (x n)) = block l m none
  window : ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop → Nonempty (Orbit U l x)
  exact : ∀ {U : Ultrafilter ℕ} (W : Orbit U l x), Exact W m (Ioo 0 1 ∩ Iic z)
  mass : ∀ {U : Ultrafilter ℕ} (W : Orbit U l x),
    volume.real (W.G W.Shadow) = z * velocity l m * Real.log 2

end Crossings.PrescriptionBridge
