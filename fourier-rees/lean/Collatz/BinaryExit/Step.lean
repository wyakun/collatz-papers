module

public import Collatz.BinaryExit.Fresh

/-!
# A single unit for all subsequent binary tests
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {X : ℤ}

theorem copowers (i j : ℕ) : Opposite ((4:ℤ)^i) (3^j) := by
  exact ⟨2*i,j,Or.inl ⟨by rw [pow_mul]; norm_num,rfl⟩⟩

theorem unit_exists (h : ¬4 ∣ X) (u K : ℕ) :
    ∃ z : ℕ, ¬4 ∣ z ∧ (4:ℤ)^(K+1) ∣ X + 3^u*(z:ℤ) := by
  let T : ℤ := 4^(K+1)
  let Z := numerator T (3^u) (-X)
  let z := (Z%T).toNat
  have hm : (z:ℤ) ≡ Z [ZMOD T] := by
    simp only [z,Int.toNat_of_nonneg (Int.emod_nonneg Z (by unfold T; positivity : T ≠ 0))]
    exact Int.mod_modEq _ _
  have hd : T ∣ X + 3^u*(z:ℤ) := by
    have he : 3^u * (z:ℤ) ≡ -X [ZMOD T] :=
      (hm.mul_left _).trans (numerator_mod (copowers (K+1) u) _)
    simpa [sub_neg_eq_add,add_comm] using Int.modEq_iff_dvd.mp he.symm
  refine ⟨z,?_,hd⟩
  intro hz
  have hx := dvd_trans (dvd_pow_self (4:ℤ) (by omega : K+1 ≠ 0)) hd
  exact h ((dvd_add_left (dvd_mul_of_dvd_right (by exact_mod_cast hz) (3^u:ℤ))).mp hx)

end

end Collatz.BinaryExit
