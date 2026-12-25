module

public import Collatz.RealWindow.Barrier

/-!
# Conditional tests on consecutive subwords
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

open Opportunities (crop crop_self crop_right crop_left)

variable {n m l N : ℕ}

lemma crop_mean (ht : l ≤ N) (p : ℝ) (f : Bits l → ℝ) :
    E p (fun x : Bits N => f (crop l x 0)) = E p f := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [E_append]
  simp only [crop_left _ _ (by omega : 0+l ≤ l),crop_self,E_const]

lemma independent (ht : m+l ≤ N) (p : ℝ) (f : Bits m → ℝ) (g : Bits l → ℝ) :
    E p (fun x : Bits N => f (crop m x 0) * g (crop l x m)) = E p f * E p g := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ N)
  rw [E_append,mul_comm,← E_mul]
  apply E_congr
  intro a
  simp only [crop_left _ _ (by omega : 0+m ≤ m),crop_self,
    crop_right _ _ (by omega : l ≤ q),E_mul,crop_mean (by omega : l ≤ q)]
  exact mul_comm _ _

def Event (z : ℝ) (P : Point) (x : Bits N) : Prop :=
  ones x (2*P.1) = P.2 ∧ z < position A B x P.1 ∧
    ∀ j < P.1, position A B x j ≤ z

def hit (z : ℝ) (P : Point) (x : Bits N) : ℝ := if Event z P x then 1 else 0

lemma hit_nn (z : ℝ) (P : Point) (x : Bits N) : 0 ≤ hit z P x := by
  unfold hit; split <;> norm_num

lemma event_initial (z : ℝ) (P : Point) (x : Bits N) (h : 2*P.1 ≤ N) :
    Event z P x ↔ Barrier.crossing A B z P.1 P.2 (crop (2*P.1) x 0) := by
  have he (j : ℕ) (hj : j ≤ 2*P.1) : ones x j = ones (crop (2*P.1) x 0) j := by
    simpa using Opportunities.crop_ones x (by simpa using h : 0+2*P.1 ≤ N) hj
  have hs (j : ℕ) (hj : j ≤ P.1) :
      position A B x j = position A B (crop (2*P.1) x 0) j := by
    rw [position,position,he _ (by omega)]
  rw [Event,Barrier.crossing,he _ le_rfl,hs _ le_rfl,count]
  exact and_congr_right' (and_congr_right' (forall_congr' (fun j =>
    forall_congr' (fun hj => by rw [hs j (le_of_lt hj)]))))

end

end Collatz.RealWindow
