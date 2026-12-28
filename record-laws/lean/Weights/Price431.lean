module

public import Weights.Projection

/-! A lower bound on the initial term of the affine identity. The
congruence for the time of return improves the price of every shorter history. -/

@[expose] public section

namespace Collatz.Weights
namespace Slow

open Histories B2 Function Finset Clock
open scoped Classical

noncomputable section

variable {x y s n t k m a b q d r i : ℕ}

open Squares.Distances

variable {w v : ℝ}

def toll (n : ℕ) : ℝ := if n < 5 then 1/3 else 5/27

lemma toll_pos (n : ℕ) : 0 < toll n := by unfold toll; split <;> norm_num

lemma toll_bound (n : ℕ) : toll n ≤ 1/3 := by unfold toll; split <;> norm_num

lemma advance_price (h : k < n) (hs : s ≤ Clock.limit k) :
    4/3 * slowGain n ≤ (3:ℝ)^k/2^s := by
  have h₁ : slowGain n ≤ slowGain (k+1) := slowGain_anti.antitone h
  have h₂ := slowGain_step k
  have h₃ := priced (le_refl k) hs
  linarith only [h₁,h₂,h₃]

lemma four_price (hk : 0 < k) (h : k+4 ≤ n) (hs : s ≤ Clock.limit k) :
    512/81 * slowGain n ≤ (3:ℝ)^k/2^s := by
  have hh : 512*slowGain (k+4) ≤ 81*slowGain k := by
    have hl : Clock.limit k + 9 ≤ Clock.limit (k+4) := by unfold Clock.limit; omega
    have ht := div_le_div_of_nonneg_left (by positivity : 0 ≤ (3:ℝ)^(k+4))
      (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hl)
    rw [pow_add (3:ℝ),pow_add (2:ℝ)] at ht
    unfold slowGain
    rw [pow_add (3:ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_left ht (by norm_num))
    exact le_of_eq (by ring)
  linarith only [hh,slowGain_anti.antitone h,priced (le_refl k) hs]

lemma nine_price (h : n ≤ k+4) (hs : s+9 ≤ Clock.limit n) :
    512/81 * slowGain n ≤ (3:ℝ)^k/2^s := by
  have he : slowGain n ≤ (3:ℝ)^(k+4) / 2^(s+9) :=
    div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hs)
  rw [pow_add,pow_add] at he
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤512/81)).trans
  exact le_of_eq (by ring)

lemma earlier_price (h : k < n) (hs : s ≤ Clock.limit k)
    (ht : (Clock.limit n+t)%9=2)
    (hb : 119 ≤ b ∨ b=15 ∧ (s+t)%9=2) :
    (15+431*toll n) * slowGain n ≤ (3:ℝ)^k/2^s*b := by
  have hp := slowGain_pos n
  rcases hb with h₁|⟨rfl,h₁⟩
  · have h₂ : (119:ℝ) ≤ b := by exact_mod_cast h₁
    have hh := mul_le_mul (advance_price h hs) h₂ (by norm_num) (by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right (toll_bound n) hp.le]
  have ha : s+9 ≤ Clock.limit n := by unfold Clock.limit at *; omega
  have hn : ¬ n < 5 := by unfold Clock.limit at *; omega
  have hh : 512/81 * slowGain n ≤ (3:ℝ)^k/2^s := by
    rcases le_total (k+4) n with he|he
    · exact four_price (by unfold Clock.limit at *; omega) he hs
    exact nine_price he ha
  rw [toll,ite_eq_right hn]
  norm_num
  linarith only [hh]

def root (r : ℕ) := if r=0 then 119 else if r=1 then 197 else if r=2 then 511 else 2395
def shiftBy (r : ℕ) := if r < 2 then 0 else if r=2 then 1 else 3
def waitFor (r : ℕ) := if r=0 then 0 else 9-2*r
def topValue (r : ℕ) := (root r:ℝ) / 2^shiftBy r
def alignedAt (r n y : ℕ) := 431*(2^shiftBy r*y) ≡ root r [MOD 3^n]

lemma project_ready (hx : x%2 = 1) (hr : r ≤ 3) (ht : alignedAt r n (U^[n] x)) :
    Projected n x (waitFor r) (topValue r) := by
  interval_cases r
  · have ht' : 431*U^[n] x ≡ 119 [MOD 3^n] := by simpa [alignedAt,root,shiftBy] using ht
    simpa [waitFor,topValue,root,shiftBy] using
      whole_project hx (by decide : step^[0] 119=119) (by decide) ht'
  · have ht' : 431*U^[n] x ≡ 197 [MOD 3^n] := by simpa [alignedAt,root,shiftBy] using ht
    simpa [waitFor,topValue,root,shiftBy] using
      whole_project hx (by decide : step^[7] 197=119) (by decide) ht'
  · simpa [waitFor,topValue,root,shiftBy] using half_project hx ht
  · simpa [waitFor,topValue,root,shiftBy,show (2:ℝ)^3=8 by norm_num] using eighth_project hx ht

lemma alignedAt.mono (h : alignedAt r n y) (hk : k ≤ n) : alignedAt r k y :=
  Nat.ModEq.of_dvd (pow_dvd_pow 3 hk) h

lemma duration_phase (hr : r ≤ 3) :
    Clock.limit (4*q+1+r) = 9*q+2+2*r := by unfold Clock.limit; omega

lemma phase_period (hr : r ≤ 3) : (Clock.limit (4*q+1+r)+waitFor r)%9 = 2 := by
  rw [duration_phase hr,waitFor]
  split <;> omega

lemma price_top (hy : y%2=1) (hr : r ≤ 3) (ht : alignedAt r n y) :
    431*table n y + 15*slowGain n ≤ topValue r := by
  obtain ⟨k,hk,x,hx,rfl,hb,hs⟩ := attain_price hy n
  obtain ⟨b,hu,h⟩ := project_ready hx hr (ht.mono hk)
  have hp : (15:ℝ) ≤ b := by exact_mod_cast (show 15 ≤ b by omega)
  have hl := mul_le_mul (priced hk hs) hp (by norm_num)
    ((slowGain_pos _).le.trans (priced hk hs))
  rw [Histories.gain,hb] at h
  linarith only [hl,h]

lemma price_previous (hy : y%2=1) (hr : r ≤ 3) (ht : alignedAt r n y)
    (he : n = 4*q+1+r) :
    431*table (n-1) y + (15+431*toll n)*slowGain n ≤ topValue r := by
  obtain ⟨k,hk,x,hx,rfl,hb,hs⟩ := attain_price hy (n-1)
  obtain ⟨b,hu,h⟩ := project_ready hx hr (ht.mono (show k ≤ n by omega))
  have hl := earlier_price (show k<n by omega) hs (he ▸ phase_period (q := q) hr) hu
  rw [Histories.gain,hb] at h
  linarith only [hl,h]

end
end Slow
end Collatz.Weights
