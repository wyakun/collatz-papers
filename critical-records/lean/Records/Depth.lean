module

public import Records.Split

/-! Section 7. Same endpoint and same odd count, with a positive
difference in durations. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Exchange Function Finset Classical

noncomputable section

variable {l d r k m a b e : ℕ} {X Z : ℕ} {cs ts : List Cut}

theorem depth_identity (hx : oddCount X (d+r) = k) (hz : oddCount Z d = k)
    (he : T^[d+r] X = T^[d] Z) :
    (num (bits X (d+r)):ℤ) = N r*(num (bits Z d):ℤ) +
      M k*((N r:ℤ)*Z-X) := by
  rw [num_bits,num_bits]
  have h₁ : (N r:ℤ) * N d * T^[d] Z = (M k:ℤ)*X + offset X (d+r) := by
    have h := affine X (d+r)
    rw [hx,he,pow_add,mul_comm (2^d)] at h
    unfold N M
    exact_mod_cast h
  have h₂ : (N d:ℤ)*T^[d] Z = (M k:ℤ)*Z + offset Z d := by
    have h := affine Z d
    rw [hz] at h
    unfold N M
    exact_mod_cast h
  linear_combination -h₁ + (N r:ℤ)*h₂

theorem depth_weight {x : Bits (d+r)} {y : Bits d} (h : count x = count y) :
    wt slope x = (1-slope)^r * wt slope y := by
  rw [wt,wt,h,show d+r-count y=r+(d-count y) by have := count_le y; omega,pow_add]
  ring

def shortened (cs : List Cut) (l k r : ℕ) (Δ : ℤ) (p : Bits m) (x : Bits (d+r)) :=
  count p = l ∧ count x = k ∧ cell cs (l+k) (num (Fin.append p x)) ∧
    ∃ X Z, bits X (d+r) = x ∧ oddCount Z d = k ∧ T^[d+r] X = T^[d] Z ∧
      (N r:ℤ)*Z-X = Δ

theorem depth_transport (cs : List Cut) (m d l k r : ℕ) (Δ : ℤ) :
    ∃ W : ℕ, E slope (fun p : Bits m => prob slope (shortened (d := d) cs l k r Δ p)) ≤
      (1-slope)^r * E slope (fun p : Bits m => prob slope (padded (d := d) cs r l k W p)) := by
  obtain ⟨W,hW⟩ := signed_exterior cs ((N m:ℤ)*M k*Δ)
  refine ⟨W,?_⟩
  rw [← E_mul]
  apply E_mono slope_bias
  intro p
  apply transport _ _ (fun x y => (num x:ℤ)= N r*(num y:ℤ)+M k*Δ) _
    (pow_nonneg slope_bias.compl.1.le _)
  · rintro x ⟨hp,hk,hc,X,Z,rfl,hz,he,hΔ⟩
    have hx := (count_bits X (d+r)).symm.trans hk
    have ht := depth_identity hx hz he
    rw [hΔ] at ht
    refine ⟨bits Z d,⟨hp,(count_bits Z d).trans hz,?_⟩,ht⟩
    intro i hi
    have hm : num (Fin.append p (bits X (d+r))) ≡
        W + M k * num p + N (m+r)*num (bits Z d) [MOD N i.b] := by
      rw [num_append,hk,N_add,← Int.natCast_modEq_iff]
      simp only [Nat.cast_add,Nat.cast_mul]
      rw [ht]
      convert ((hW i hi).add_right ((M k:ℤ)*num p)).add_right
        ((N m:ℤ)*N r*num (bits Z d)) using 1
      ring
    have hh := hc i hi
    rwa [Cut.hit,Interior.angle_congr hm] at hh
  · intro x y z hx hy h h'
    apply num_injective (hx.2.1.trans hy.2.1.symm)
    exact_mod_cast h.trans h'.symm
  intro x y hx hy _
  exact (depth_weight (hx.2.1.trans hy.2.1.symm)).le

/-- For a fixed duration split and fixed signed displacement. The
deterministic zero block is never sampled as independent letters. -/
theorem same_depth {B v : ℝ} {D : ℕ}
    (hf : ∀ j ≥ D, FreeAt B v j)
    (h₁ : Fits B v D 0 0 a cs)
    (h₂ : Fits B v D (a+b+r+e) (a+b+r+e) d ts)
    (ho : ∀ i ∈ cs, i.b ≤ a+b+r+e ∨ d = 0) (hl : l ≤ a+b) (k : ℕ) (Δ : ℤ) :
    E slope (fun p : Bits (a+b) =>
      prob slope (shortened (d := e+d) (ts ++ cs) l k r Δ p)) ≤
        (1-slope)^r * (3^(ts ++ cs).length * volume (ts ++ cs)) := by
  obtain ⟨W,h⟩ := depth_transport (ts ++ cs) (a+b) (e+d) l k r Δ
  exact h.trans (mul_le_mul_of_nonneg_left (padded_bound hf h₁ h₂ ho hl k W)
    (pow_nonneg slope_bias.compl.1.le _))

end
end Collatz.B2
