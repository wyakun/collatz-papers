module

public import Collatz.RealWindow.Terms

/-!
# Testing a common future after the observed crossing
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

variable {N n : ℕ} {p z : ℝ} {P : Point} {x : Bits N}

theorem cross_sum (hp : Bias p) (S : Finset Point) (h : ∀ P ∈ S, 2*P.1 ≤ N)
    (z : ℝ) : ∑ P ∈ S, cross p z P ≤ 1 := by
  have he := E_mono hp (hit_sum (N:=N) S z)
  rw [E_sum _ _ (fun P x => hit z P x),E_const] at he
  rwa [sum_congr rfl (fun P hP => hit_mean (p:=p) (z:=z) (P:=P) (h P hP))] at he

def test (z : ℝ) (P : Point) (y : Future n) : ℝ :=
  if Fast y then if 20*whites (multiplier y) (12*n) (amp z P) ≤ n then 1 else 0 else 1

lemma test_nn (z : ℝ) (P : Point) (y : Future n) : 0 ≤ test z P y := by
  rw [test]; split
  · split <;> norm_num
  norm_num

def future (n t : ℕ) (x : Bits N) : Future n :=
  Opportunities.crop (2*depth n) x (2*t)

def entry (n : ℕ) (z : ℝ) (P : Point) (x : Bits N) : ℝ :=
  hit z P x * test z P (future n P.1 x)

lemma entry_nn (n : ℕ) (z : ℝ) (P : Point) (x : Bits N) : 0 ≤ entry n z P x :=
  mul_nonneg (hit_nn _ _ _) (test_nn _ _ _)

lemma entry_mean (h : 2*P.1+2*depth n ≤ N) :
    E p (fun x : Bits N => entry n z P x) =
      E p (fun y : Future n => cross p z P * test z P y) := by
  rw [E_mul]
  simp only [entry,hit_prefix _ (by omega : 2*P.1 ≤ N),future]
  exact independent h p (first z P) (test z P)

end

end Collatz.RealWindow
