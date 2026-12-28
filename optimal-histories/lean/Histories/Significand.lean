module

public import Histories.Stability

/-! The normalized source is recovered as the odd part of a positive dyadic. Coordinates in the phase sets are logarithmic. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

variable {i : ℤ} {c : ℝ}

def HasOddPart (v : ℝ) (z : ℕ) : Prop :=
  z%2 = 1 ∧ ∃ a b : ℕ, (2:ℝ)^b * v = 2^a * z

lemma HasOddPart.unique {v : ℝ} (hx : HasOddPart v x) (hz : HasOddPart v z) : x = z := by
  obtain ⟨hx,a,b,he⟩ := hx
  obtain ⟨hz,r,s,hf⟩ := hz
  have ht : (2:ℝ)^(s+a)*x = 2^(b+r)*z := by
    rw [pow_add,pow_add,mul_assoc,mul_assoc,← he,← hf]
    ring
  exact (dyadic_unique hx hz (show 2^(s+a)*x = 2^(b+r)*z by exact_mod_cast ht)).1

theorem normalized_source (hx : x%2=1) (hz : z%2=1) (he : U^[n] x = U^[k] z) :
    (2:ℝ)^dur k z * (3^((n:ℤ)-k) * x * exp (cost n x-cost k z)) = 2^dur n x * z := by
  have h₁ := mul_pos (gain_pos n x) (real_pos hx)
  have h₂ := mul_pos (gain_pos k z) (real_pos hz)
  rw [energy_gain hx,energy_gain hz,he,sub_sub_sub_cancel_left,exp_sub,
    exp_log h₂,exp_log h₁,zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0),zpow_natCast,zpow_natCast,
    gain,gain]
  have := real_pos hx
  field_simp

theorem Point.odd_part (hx : x%2=1) (hp : Point x i z c) :
    HasOddPart (3^i * x * exp c) z := by
  obtain ⟨hz,n,k,rfl,he,rfl⟩ := hp
  exact ⟨hz,_,_,normalized_source hx hz he⟩

theorem read_phase (hx : x%2=1) (hs : 0 < share x i) :
    (Permanent z ∧ Source x i z) ↔ HasOddPart (3^i * x * exp (exactMin x i)) z := by
  obtain ⟨u,hu⟩ := (exact_least hx i).1
  have hp : Permanent u := from_minimum hx (by
    rw [floor_rec hx i,min_eq_left ((share_pos hx i).mp hs).le]
    exact hu) hs
  have hq := hu.odd_part hx
  constructor
  · rintro ⟨hz,h⟩
    rwa [winner_unique hx hz h hp ⟨_,hu⟩]
  intro h
  rw [h.unique hq]
  exact ⟨hp,_,hu⟩

end
end Collatz.Histories
