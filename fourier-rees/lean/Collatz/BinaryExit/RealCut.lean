module

public import Collatz.BinaryExit.Decay

/-!
# Reduction to real observations
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

/-- No binary digit has been lost through the radius. -/
def realPart (β : ℝ) (H i : ℕ) (k : ℤ) (g : Grid) :=
  if (4:ℤ)^cut g k H ∣ g.num k 0 then oneScale β H i k g else 0

def RealCut : Prop :=
  ∀ d β : ℝ, 0 < d → 0 < β →
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ p : ℝ, d ≤ p → p ≤ 1-d →
      ∀ H n : ℕ, 6*H ≤ n → ∀ u e k i,
        E p (fun x : Bits n => realPart β H i k (grid u e x)) ≤ C * exp (-b*i)

lemma split_observation (β : ℝ) (H i : ℕ) (k : ℤ) (g : Grid) :
    oneScale β H i k g = realPart β H i k g + lost β H i k g := by
  rw [realPart,lost]
  split <;> simp

theorem observation (hr : RealCut) : Observation := by
  intro d β hd hβ
  obtain ⟨b,C,hb,hC,h⟩ := hr d β hd hβ
  let a := min (1/10) (β/4)
  have ha : 0 < a := by unfold a; positivity
  have hz := factor_pos hd
  refine ⟨min b (a/512),C + (factor d+1)*exp a,by positivity,by positivity,?_⟩
  intro p hp hp' H n hn u e k i
  simp only [split_observation β H i k,E_add]
  rw [add_mul]
  have hey {x y z : ℝ} (h : x ≤ y) (hz : 0 < z) :
      z * exp (-y*i) ≤ z * exp (-x*i) := by
    gcongr
  exact add_le_add ((h p hp hp' H n hn u e k i).trans (hey (min_le_left _ _) hC))
    ((binary hd hp hp' hβ ha (min_le_left _ _) (min_le_right _ _) hn u e k i).trans
      (hey (min_le_right _ _) (by positivity)))

end

end Collatz.BinaryExit
