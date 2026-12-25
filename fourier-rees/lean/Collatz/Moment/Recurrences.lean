module

public import Collatz.Moment.Cuts

/-!
# The exact integer carries with opposite reading directions
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier Subspace

noncomputable section

namespace Cuts

variable (G : Cuts)

def forward (k j : ℕ) := ((G.v j:ℤ)*G.Z k (j+1)-G.Z k j)/G.A (j+1)

def backward (k j : ℕ) := (G.W k j - (G.v j:ℤ)*G.W k (j+1))/((G.U:ℤ)*G.A (j+1))

lemma a_step (j : ℕ) : (G.A j:ℤ) = (G.A (j+1):ℤ)*G.u j := by
  exact_mod_cast G.dropA j

lemma b_step (j : ℕ) : (G.B j:ℤ) = (G.B (j+1):ℤ)*G.v j := by
  exact_mod_cast G.dropB j

lemma a_dvd (j : ℕ) : (G.A (j+1):ℤ) ∣ G.A j := ⟨_,G.a_step j⟩

theorem forward_eq (k j : ℕ) :
    G.A (j+1)*G.forward k j = (G.v j:ℤ)*G.Z k (j+1)-G.Z k j := by
  apply Int.mul_ediv_cancel'
  apply Int.dvd_of_dvd_mul_left_of_gcd_one _ (G.inverse (j+1)).coprime
  have ha := (G.Z_mod k j).of_dvd (G.a_dvd j)
  have hb := (G.Z_mod k (j+1)).mul_right (G.v j:ℤ)
  rw [G.b_step j,← mul_assoc] at ha
  have hd := (ha.trans hb.symm).dvd
  convert hd using 1
  ring

theorem backward_eq (k j : ℕ) :
    ((G.U:ℤ)*G.A (j+1))*G.backward k j = G.W k j-(G.v j:ℤ)*G.W k (j+1) := by
  apply Int.mul_ediv_cancel'
  have ha := (G.W_mod k j).of_dvd (mul_dvd_mul_left (G.U:ℤ) (G.a_dvd j))
  have hb := (G.W_mod k (j+1)).mul_right (G.v j:ℤ)
  rw [G.b_step j,← mul_assoc (k:ℤ)] at ha
  have hd := (hb.trans ha.symm).dvd
  rwa [mul_comm (G.W k (j+1))] at hd

end Cuts

end

end Collatz.Moment
