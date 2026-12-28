module

public import Weights.Lift431
public import Histories.Representative

/-! Ordinary odd realizations of the prefixes of the periodic tail.
After the initial gap two the gap block 2,1,2,4 repeats. -/

@[expose] public section

namespace Collatz.Weights
namespace Slow

open Histories B2 Function Finset Clock
open scoped Classical

noncomputable section

variable {x y s n t k m a b q d r i : ℕ}

open Squares.Distances

lemma forward {u v : ℕ} (e : 2^a*v = 3*u+431) (ho : v%2=1)
    (h : 431*x = u + 2^(a+i+1)*r) :
    exponent x = a ∧ 431*U x = v + 2^(i+1)*(3*r) := by
  let z := v+2^(i+1)*(3*r)
  have hz : z%2=1 := by unfold z; rw [pow_succ',mul_assoc]; omega
  have he : 2^a*z = 431*(3*x+1) := by
    unfold z
    rw [mul_add,← mul_assoc,← pow_add,← add_assoc,e]
    rw [show 431*(3*x+1)=3*(431*x)+431 by ring,h]
    ring
  have hd : 431 ∣ z :=
    ((by decide : Nat.Coprime 431 2).pow_right a).dvd_of_dvd_mul_left
      (he ▸ dvd_mul_right 431 (3*x+1))
  obtain ⟨y,hy⟩ := hd
  have hv : 2^a*y = 3*x+1 := by
    rw [hy,mul_left_comm] at he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 431) he
  rw [hy] at hz
  obtain ⟨hr,hg⟩ := step_values hv (by omega)
  exact ⟨hg,hr ▸ hy.symm⟩

lemma advance {u v : ℕ} (e : 2^a*v = 3*u+431) (ho : v%2=1)
    (h : 431*U^[n] x = u + 2^(a+i+1)*(3^n*d)) :
    dur (n+1) x = dur n x + a ∧ 431*U^[n+1] x = v + 2^(i+1)*(3^(n+1)*d) := by
  obtain ⟨he,hf⟩ := forward e ho h
  rw [dur_succ,he,iterate_succ_apply',pow_succ' 3,mul_assoc (3:ℕ)]
  exact ⟨rfl,hf⟩

lemma four_gaps (h : 431*U^[n] x = 119 + 2^(9+i+1)*(3^n*d)) :
    lastGap n x = 2 ∧ lastGap (n+1) x = 1 ∧ lastGap (n+2) x = 2 ∧
    lastGap (n+3) x = 4 ∧ dur (n+4) x = dur n x + 9 ∧
    431*U^[n+4] x = 119 + 2^(i+1)*(3^(n+4)*d) := by
  rw [show 9+i=2+(7+i) by omega] at h
  obtain ⟨e₁,h₁⟩ := advance (by decide : 2^2*197=3*119+431) (by decide) h
  rw [show 7+i=1+(6+i) by omega] at h₁
  obtain ⟨e₂,h₂⟩ := advance (by decide : 2^1*511=3*197+431) (by decide) h₁
  rw [show 6+i=2+(4+i) by omega] at h₂
  obtain ⟨e₃,h₃⟩ := advance (by decide : 2^2*491=3*511+431) (by decide) h₂
  obtain ⟨e₄,h₄⟩ := advance (by decide : 2^4*119=3*491+431) (by decide) h₃
  refine ⟨?_,?_,?_,?_,?_,h₄⟩
  · rw [after] at e₁
    exact Nat.add_left_cancel e₁
  · rw [after] at e₂
    exact Nat.add_left_cancel e₂
  · rw [after] at e₃
    exact Nat.add_left_cancel e₃
  · rw [after] at e₄
    exact Nat.add_left_cancel e₄
  rw [e₄,e₃,e₂,e₁,add_assoc,add_assoc,add_assoc]

lemma blocks (h : 431*x = 15 + 2^(9*q+2+i+1)*d) :
    dur (4*q+1) x = 9*q+2 ∧
    431*U^[4*q+1] x = 119 + 2^(i+1)*(3^(4*q+1)*d) := by
  induction q generalizing i with
  | zero =>
    have hc : 431*U^[0] x = 15 + 2^(2+i+1)*(3^0*d) := by simpa using h
    simpa using advance (by decide : 2^2*119=3*15+431) (by decide) hc
  | succ q ih =>
    rw [show 9*(q+1)+2+i=9*q+2+(9+i) by omega] at h
    obtain ⟨hd,hr⟩ := ih h
    obtain ⟨_,_,_,_,hs,h₀⟩ := four_gaps hr
    rw [show 4*(q+1)+1=4*q+1+4 by omega]
    exact ⟨hs.trans (hd ▸ by omega),h₀⟩

lemma locate_block (h : 431*x = 15 + 2^(9*q+2+i+1)*d) :
    431*U^[4*q+1] x ≡ 119 [MOD 3^(4*q+1)] := by
  rw [(blocks h).2,mul_left_comm,add_comm 119]
  exact Nat.ModEq.modulus_mul_add

lemma block_bias (h : 431*x = 15 + 2^(9*q+2+i+1)*d) :
    431*bias (4*q+1) x + 15*slowGain (4*q+1) = 119 := by
  obtain ⟨hd,hr⟩ := blocks h
  have hx : 431*(x:ℝ) = 15+2^(9*q+2+i+1)*(d:ℝ) := by exact_mod_cast h
  have hy : 431*(U^[4*q+1] x:ℝ) = 119+2^(i+1)*(3^(4*q+1)*(d:ℝ)) := by exact_mod_cast hr
  rw [slowGain,show Clock.limit (4*q+1) = 9*q+2 by unfold Clock.limit; omega,
    bias,Histories.gain,hd]
  rw [add_assoc (9*q+2),pow_add (2:ℝ) (9*q+2)] at hx
  field_simp
  linear_combination 2^(9*q+2)*hy - 3^(4*q+1)*hx

lemma block_odd (h : 431*x = 15 + 2^(9*q+2+i+1)*d) : x%2 = 1 := by
  rw [pow_succ',mul_assoc] at h
  omega

lemma block_gain (h : 431*x = 15 + 2^(9*q+2+i+1)*d) :
    Histories.gain (4*q+1) x = slowGain (4*q+1) := by
  rw [Histories.gain,slowGain,(blocks h).1,
    show Clock.limit (4*q+1)=9*q+2 by unfold Clock.limit; omega]

theorem align (n : ℕ) : ∃ x d : ℕ, 431*x = 15+2^n*d := by
  obtain ⟨k,_,hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((by decide : Nat.Coprime 2 431).pow_left n) (by decide)
  have hp : 2^n*k ≡ 1 [MOD 431] := hk
  have he : 15 + 2^n*(k*416) ≡ 0 [MOD 431] := by
    rw [← mul_assoc]
    exact ((hp.mul_right 416).add_left 15).trans (by decide)
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp he
  exact ⟨x,k*416,hx.symm⟩

end
end Slow
end Collatz.Weights
