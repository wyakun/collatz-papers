module

public import Collatz.SparseMoment.Estimate

/-!
# The sparse input to the exchange theorem
-/

@[expose] public section

namespace Collatz.SparseMoment

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open Opening (discount scale)
open NearbyTotals (bonus)

noncomputable section

theorem discounted_le (β p : ℝ) (h e D b : ℕ) (k : ℤ) (x : Bits (2*D)) :
    Exchange.discounted p (β*p) h e D b k
        (Exchange.sparseCost (amount β) p h e D b k) x ≤
      raw β p (D/3) D (b+h) e k x := by
  rw [Exchange.discounted]
  split
  · exact le_rfl
  exact (exp_pos _).le

/-- Uniform down to arbitrarily small positive bias, including all short
segments, all initial exponents and the zero frequency. -/
theorem sparse : Exchange.Sparse := by
  intro β hβ
  refine ⟨1/8,amount β,4*exp 1,by norm_num,amount_pos hβ,?_,?_⟩
  · linarith only [add_one_le_exp 1]
  intro p hp hp' h e D b _ k
  have hpb : Bias p := ⟨hp,by linarith⟩
  exact (E_mono hpb (discounted_le β p h e D b k)).trans
    (estimate hβ hpb hp' (by omega : 2*(D/3) ≤ D) le_rfl (b+h) e k)

end

end Collatz.SparseMoment
