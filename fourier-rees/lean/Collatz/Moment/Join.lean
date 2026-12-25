module

public import Collatz.Moment.Recurrences

/-!
# Glue at every cut and equality of phases at a mixed pair
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier Subspace

noncomputable section

namespace Cuts

variable (G : Cuts)

lemma bridge (k j : ℕ) :
    (G.A j:ℤ) ∣ G.V * G.Z k j - G.W k j := by
  have h := (G.W_mod k j).of_dvd (dvd_mul_left (G.A j:ℤ) G.U)
  exact (h.trans (G.Z_mod k j).symm).dvd

theorem glue (k j : ℕ) : ∃ d : ℤ, G.V*G.z k j-G.U*G.w k j=d := by
  obtain ⟨d,hd⟩ := G.bridge k j
  have ha : 0 < (G.A j:ℝ) := by exact_mod_cast G.a_pos j
  have hu : 0 < (G.U:ℝ) := by exact_mod_cast G.U_pos
  refine ⟨d,?_⟩
  rw [z,w]
  field_simp
  have he := congrArg (fun t : ℤ => (t:ℝ)) hd
  push_cast at he
  linarith only [he]

theorem meet {j : ℕ} (hu : G.u j = G.U) (hv : G.v j = G.V) (k : ℕ) :
    G.Z k j = G.W k (j+1) := by
  have ha : (G.A j:ℤ) = G.U*(G.A (j+1):ℤ) := by rw [G.a_step j,hu,mul_comm]
  have hz := G.Z_mod k j
  rw [G.b_step j,hv,← mul_assoc (k:ℤ),mul_comm ((k:ℤ)*_)] at hz
  have hw := G.W_mod k (j+1)
  rw [← ha] at hw
  have hh := (hz.trans (hw.mul_left (G.V:ℤ)).symm).dvd
  rw [← mul_sub] at hh
  have hd := Int.dvd_of_dvd_mul_right_of_gcd_one hh (G.inverse j).coprime
  have h₁ := G.Z_size k j
  have h₂ := G.W_size k (j+1)
  rw [← ha] at h₂
  exact (sub_eq_zero.mp (multiple_vanish hd (by rw [abs_lt]; omega))).symm

lemma meet_phase {j : ℕ} (hu : G.u j = G.U) (hv : G.v j = G.V) (k : ℕ) :
    G.z k j = G.w k (j+1) := by
  rw [z,w,G.meet hu hv,G.dropA j,hu,Nat.cast_mul,mul_comm (G.U:ℝ)]

end Cuts

end

end Collatz.Moment
