module

public import Collatz.Watch.Register
public import Collatz.Exchange.Inputs

/-!
# Decoding and the exponential budget for compact densities
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

variable {g : Grid} {H : ℕ} {a C : ℝ}

lemma pack (hs : Short g (3*H)) (hg : ∀ j < 3*H, g.gain j = 4) :
    ∑ d ∈ book g H, exp (-21*charge g d H) ≤ 2 := by
  have hu := kraft (book_apart g H) hs hg
  rwa [sum_image ((Nat.cast_injective (R := ℤ)).injOn)] at hu

/-- The record data used by the frequency separation argument,
with any common normalization whose product with a is at least 21. -/
theorem coding (hs : Short g (3*H)) (hg : ∀ j < 3*H, g.gain j = 4)
    (ha : 0 < a) (hC : 2 ≤ C) (hc : 21 ≤ C*a) :
    Code g H (fun k => a*charge g k H) C := by
  refine ⟨book g H,number g H,fun d => a*charge g d H,in_book g H,
    fun _ _ he => (Match.of_eq he).1,fun k => ⟨mul_nonneg ha.le (charge_nn _ _ _),
      congrArg (a*·) (number_spec g H k).2⟩,?_,?_⟩
  · intro k j hj hj' hn
    have h := late (H := H) ⟨fun i hi => hs.gain i (by omega),
      fun i hi => hs.ratio i (by omega)⟩ hj' hn
    have he : ((H/2:ℕ):ℝ)+2 ≤ (j:ℝ)+2 := by exact_mod_cast Nat.add_le_add_right hj 2
    apply ((log_le_log (by positivity) he).trans h).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (charge_nn _ _ _)
  refine (le_trans ?_ (pack hs hg)).trans hC
  apply sum_le_sum
  intro d _
  exact exp_le_exp.mpr (by
    rw [← mul_assoc,neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (charge_nn _ _ _))

end

end Collatz.Watch
