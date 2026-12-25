module

public import Collatz.Watch.Window

/-!
# Conditional word averages at one radius
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

def Uniform (p β a C : ℝ) (H : ℕ) :=
  ∀ D, 3*H ≤ D → ∀ n, 2*D ≤ n → ∀ u e k,
    E p (fun z : Bits n => whole β a D H k (grid u e z)) ≤ C

variable {p β a C : ℝ} {D H r n : ℕ}

lemma first_nn (β a : ℝ) (H : ℕ) (k : ℤ) (g : Grid) : 0 ≤ initial β a H k g := by
  unfold initial
  split <;> positivity

theorem radius_bound (hp : Bias p) (hr : r < 2*H) (ht : 3*H ≤ D)
    (hn : 2*D ≤ n) (ih : Uniform p β a C (H-length r))
    (u e : ℕ) (k : ℤ) :
    E p (fun z : Bits n =>
      atRadius r (fun x => whole β a D H k (grid u e x)) u e H k z) ≤
    C * E p (fun z : Bits n =>
      atRadius r (fun x => initial β a H k (grid u e x)) u e H k z) := by
  have hl := room hr
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*length r ≤ n)
  rw [E_append,E_append (2*length r) m p
    (fun z => atRadius r (fun x => initial β a H k (grid u e x)) u e H k z),← E_mul]
  apply E_mono hp
  intro x
  simp only [compare_whole hr ht,compare_first hr,E_mul,E_const]
  rw [mul_comm C]
  apply mul_le_mul_of_nonneg_left (ih _ (by omega) m (by omega) _ _ _)
  unfold atRadius
  split
  · apply first_nn
  exact le_rfl

end

end Collatz.Watch
