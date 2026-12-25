module

public import Collatz.MarkSpacing.Cardinal

/-!
# Replacing a candidate by its crossing probability
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

def cross (p z : ℝ) (P : Point) :=
  prob p (Barrier.crossing A B z P.1 P.2 (m:=2*P.1))

def varianceFloor (d : ℝ) := B^2 * d^2

def constant (d : ℝ) := 2*(log 4*Barrier.factor (log 4) (varianceFloor d)) / d^2

variable {d p z : ℝ} {n : ℕ} {P : Point}

lemma variance_pos (hd : 0 < d) : 0 < varianceFloor d := by
  have := B_pos
  rw [varianceFloor]
  positivity

lemma constant_pos (hd : 0 < d) : 0 < constant d := by
  have h := one_pos.trans_le (Barrier.factor_ge log4_pos.le (variance_pos hd))
  have := log4_pos
  unfold constant
  positivity

lemma variance_lower (hd : 0 < d) (h₁ : d ≤ p) (h₂ : p ≤ 1-d) :
    d^2 ≤ varBit p := by
  rw [sq,varBit]
  exact mul_le_mul h₁ (by linarith) hd.le (hd.le.trans h₁)

lemma variance_factor (hd : 0 < d) (h₁ : d ≤ p) (h₂ : p ≤ 1-d) :
    varianceFloor d ≤ B^2*varBit p :=
  mul_le_mul_of_nonneg_left (variance_lower hd h₁ h₂) (sq_nonneg _)

lemma atom (hd : 0 < d) (h₁ : d ≤ p) (h₂ : p ≤ 1-d)
    (hm : 2 ≤ base n) (h : base n ≤ P.1) :
    cross p z P ≤ constant d * U p n := by
  have hp : Bias p := ⟨hd.trans_le h₁,by linarith⟩
  exact Barrier.uniform_atom hp z P.2 hm h A_small A_upper (variance_pos hd)
    (variance_factor hd h₁ h₂) (by positivity : 0 < d^2) (variance_lower hd h₁ h₂)

end

end Collatz.MarkSpacing
