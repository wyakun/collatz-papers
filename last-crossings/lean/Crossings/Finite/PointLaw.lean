module
public import Crossings.Finite.Prefix
public import Crossings.Finite.Testing
public import Crossings.Finite.Witness
public import Crossings.Geometry.Cover

/-! The one-position limiting consequence used for moving scales.
The countable exceptional cover may depend on the whole list sequence.
The relation Q used in its classes is the one charged by the packing bound. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry

def PointLaw : Prop :=
  ∀ {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x),
    ∃ Q, Budget W.p W.T Q W.p ∧
      ∀ (C : Format) (s : ℕ) (B : ℕ → Finset ℂ) (h : ℕ → ℝ),
      (∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s) →
      Tendsto (fun n => h n / H n) U (𝓝 0) →
      ∃ E : Set ℝ, ClassCover Q E ∧ ∀ t ∈ Set.Icc 0 W.T, t ∉ E →
        ∀ i : ℕ → ℕ, (∀ᶠ n in (U : Filter ℕ), i n ≤ J n) → Lim U H i t →
          Independent (k:=1) U C B h x (fun n _ => i n)

/-- The two-term application of the monomial lemma for cycles. -/
def ProductGap : Prop :=
  ∀ {U : Ultrafilter ℕ} {N Q : ℕ → ℕ}, (U : Filter ℕ) ≤ atTop →
    Tendsto N U atTop → (∀ᶠ n in (U : Filter ℕ), Q n ≤ N n) → ∀ c : ℝ, 0 < c →
      ¬ ∀ᶠ n in (U : Filter ℕ),
        |(2:ℝ)^(N n) / 3^(Q n) - 1| ≤ Real.exp (-c * N n)

end Finite
end Crossings
