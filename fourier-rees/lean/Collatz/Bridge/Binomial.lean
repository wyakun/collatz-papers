module

public import Collatz.Bridge.Law
public import Collatz.Window.Paths
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Exact binomial mass with the Stirling factors separated
-/

@[expose] public section

namespace Collatz.Bridge

open Finset Classical Rates Real Stirling

noncomputable section

theorem atom_choose (q : ℝ) (n k : ℕ) :
    Rates.atom q n k = n.choose k * q^k * (1-q)^(n-k) := by
  rw [Rates.atom,prob_sum,← Window.unrestricted, Window.paths]
  push_cast
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases hw : count w = k
  · have h : Window.Meets false w k := ⟨hw,by simp⟩
    simp [hw,h,wt]
  · have h : ¬ Window.Meets false w k := fun hh => hw hh.1
    simp [hw,h]

def tilt (q : ℝ) (n k l : ℕ) :=
  ((n:ℝ)*q/k)^k * ((n:ℝ)*(1-q)/l)^l

lemma atom_quotient (q : ℝ) {n k l : ℕ} (h : k+l=n) :
    Rates.atom q n k = (n.factorial:ℝ) / (k.factorial * (l.factorial:ℝ)) *
      (q^k * (1-q)^l) := by
  have he := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
  rw [show n-k=l by omega] at he
  have hc : (n.choose k:ℝ) = (n.factorial:ℝ) / (k.factorial * (l.factorial:ℝ)) := by
    rw [eq_div_iff (by positivity),← mul_assoc]
    exact_mod_cast he
  rw [atom_choose,show n-k=l by omega,hc,mul_assoc]

lemma atomic_factor (q : ℝ) {n k l : ℕ} (h : k+l=n) (hk : 0 < k) (hl : 0 < l) :
    Rates.atom q n k = stirlingSeq n / (stirlingSeq k * stirlingSeq l) *
      (√(2*n:ℝ) / (√(2*k:ℝ) * √(2*l:ℝ))) * tilt q n k l := by
  have hn : 0 < n := by omega
  rw [atom_quotient q h]
  unfold stirlingSeq tilt
  rw [show ((n : ℝ) / exp 1)^n = ((n:ℝ)/exp 1)^k * ((n:ℝ)/exp 1)^l by rw [← pow_add,h]]
  simp only [div_pow,mul_pow]
  field_simp

def varianceTerm (n k l : ℕ) :=
  (1 + 1/(n:ℝ)) / (2*((k:ℝ)/n)*((l:ℝ)/n))

theorem scaled_atom (q : ℝ) {n k l : ℕ} (h : k+l=n) (hk : 0 < k) (hl : 0 < l) :
    rt n * Rates.atom q n k = stirlingSeq n / (stirlingSeq k * stirlingSeq l) *
      √(varianceTerm n k l) * tilt q n k l := by
  have hn : 0 < n := by omega
  have hs : rt n * (√(2*n:ℝ) / (√(2*k:ℝ) * √(2*l:ℝ))) = √(varianceTerm n k l) := by
    rw [rt,← sqrt_mul (by positivity : (0:ℝ) ≤ 2*k),
      ← sqrt_div (by positivity),← sqrt_mul (by positivity)]
    congr 1
    unfold varianceTerm
    field_simp
  rw [atomic_factor q h hk hl,← hs]
  ring

end

end Collatz.Bridge
