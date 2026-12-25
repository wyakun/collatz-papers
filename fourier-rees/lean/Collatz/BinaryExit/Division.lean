module

public import Collatz.BinaryExit.Step

/-!
# The exact affine lift after loss of divisibility
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {u e n t K j z : ℕ} {X k : ℤ}

lemma cancel_four {i v : ℕ} {s a : ℤ}
    (h : 4^i*s ≡ 4^i*a [ZMOD (3:ℤ)^v]) : s ≡ a [ZMOD (3:ℤ)^v] := by
  simpa [(copowers i v).symm.coprime] using
    h.cancel_left_div_gcd (by positivity)

lemma merge (g : Grid) (h : ∀ j, g.gain j = 4) (k : ℤ) (i : ℕ) :
    g.num k 0 ≡ 4^i * g.num k i [ZMOD g.A i] := by
  induction i with
  | zero => rw [pow_zero,one_mul]
  | succ i ih =>
    have he : g.num k i ≡ 4 * g.num k (i+1) [ZMOD g.A (i+1)] := by
      rw [Int.modEq_iff_dvd,← h i,← g.carry_eq]
      exact dvd_mul_right _ _
    rw [pow_succ,mul_assoc]
    exact (ih.of_dvd (g.dec i)).trans (he.mul_left _)

theorem quotient {g : Grid} (hg : ∀ i, g.gain i = 4)
    (hx : g.num k 0 = 4^t * X)
    (hz : (4:ℤ)^(K+1) ∣ X + 3^u*(z:ℤ)) (hj : j ≤ K)
    {q : ℕ} (ha : g.A (t+1+j) = 3^(u-q)) :
    ∃ w : ℤ, X + 3^u*(z:ℤ) =
      4^(j+1) * (g.num k (t+1+j) + 3^(u-q)*w) := by
  have hm := merge g hg k (t+1+j)
  rw [hx,ha,show t+1+j = t+(j+1) by omega,pow_add,mul_assoc] at hm
  have hi := cancel_four hm
  obtain ⟨a,he⟩ := dvd_trans (pow_dvd_pow (4:ℤ) (Nat.succ_le_succ hj)) hz
  have hs : X ≡ 4^(j+1)*a [ZMOD (3:ℤ)^(u-q)] := by
    rw [← he,Int.modEq_iff_dvd,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le _ _)) _
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp (cancel_four (hi.symm.trans hs))
  rw [show t+(j+1) = t+1+j by omega] at hw
  exact ⟨w, by rw [he,← hw,add_sub_cancel]⟩

end

end Collatz.BinaryExit
