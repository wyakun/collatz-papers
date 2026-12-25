module

public import Collatz.Opening.Product

/-!
# Conditional averaging over all possible first whites
-/

@[expose] public section

namespace Collatz.Opening

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks Sliding
open NearbyTotals (score score_ge score_le score_of bonus)

noncomputable section

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

def Uniform (p b : ℝ) (M H : ℕ) :=
  H ≤ M → ∀ D, 2*H ≤ D → ∀ N, 2*D ≤ N → ∀ u e k,
    E p (whole p b M H D u e k (N:=N)) ≤ 2

def StartBound (p b : ℝ) :=
  ∀ H N, 4*H ≤ N → ∀ u e k, (∑ L ∈ range H, E p (initial p b L u e k (N:=N))) ≤ 1/2

theorem conditional (hp : Bias p) (hl : L < H) (hm : H ≤ M)
    (hd : 2*H ≤ D) (hn : 2*D ≤ N) (ih : Uniform p b M (H-stop L))
    (u e : ℕ) (k : ℤ) :
    E p (piece p b L M H D u e k (N:=N)) ≤
      2 * E p (initial p b L u e k (N:=N)) := by
  obtain ⟨hs,ht,_⟩ := remainder hl hd
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*stop L ≤ N)
  rw [E_append,E_append (2*stop L) m p (initial p b L u e k),← E_mul]
  apply E_mono hp
  intro a
  apply (E_mono hp (product hl hm hd p b u e k a)).trans
  simp only [initial_prefix,E_mul,E_const]
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (ih (by omega) _ ht m (by omega) _ _ _)
    (initial_nn _ _ _ _ _ _ _)

theorem iterate (hp : Bias p) (hb : 0 ≤ b) (hi : StartBound p b) (M H : ℕ) :
    Uniform p b M H := by
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    intro hm D hd n hn u e k
    apply (E_mono hp (upper p hb M H D u e k)).trans
    rw [E_add,E_const,E_sum]
    have h := sum_le_sum (s:=range H) fun L hl =>
      conditional hp (mem_range.mp hl) hm hd hn
        (ih _ (remainder (mem_range.mp hl) hd).2.2) u e k
    rw [← mul_sum] at h
    apply (add_le_add le_rfl h).trans
    linarith only [hi H n (by omega) u e k]

end

end Collatz.Opening
