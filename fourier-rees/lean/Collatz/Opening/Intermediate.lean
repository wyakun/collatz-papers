module

public import Collatz.Opening.Recent

/-!
# Long binary exits and the uniqueness of their possible time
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

open Collatz.Subspace (numerator)
open BinaryExit (Break origin)

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

theorem long_run (hp : Bias p) (hp' : p ≤ 1/2) (hn : 2*(t+1) ≤ N)
    (hb : Break (numerator (3^u) (2^e) k) t)
    (hr : 1 ≤ p * √((t:ℝ)+2)) :
    E p (loss p (t+1) u e k (N:=N)) ≤ BinaryExit.factor (1/2) := by
  apply (E_mono hp (loss_le p hn u e k)).trans
  rw [E_mul]
  exact (mul_le_mul_of_nonneg_left
    (BinaryExit.sparse_decay hp hp' hb hn rfl hr) (boost_pos (t+1)).le).trans_eq
      (inverse_rate (t+1))

theorem binary_mean (hp : Bias p) (hp' : p ≤ 1/2) (hn : 2*L ≤ N)
    (h : Miss p L u e k x) :
    E p (loss p L u e k (N:=N)) ≤ 2210 := by
  rcases lt_or_ge (p*√((L:ℝ)+1)) 1 with hr|hr
  · exact (intermediate hp hn u e k hr).trans (by norm_num)
  obtain ⟨t,rfl,hb⟩ := h.boundary hn
  rw [Nat.cast_succ,add_assoc,one_add_one_eq_two] at hr
  exact (long_run hp hp' hn hb hr).trans (by norm_num [BinaryExit.factor])

lemma Miss.unique {L' N' : ℕ} {x' : Bits N'} (h : Miss p L u e k x)
    (h' : Miss p L' u e k x') (hn : 2*L ≤ N) (hn' : 2*L' ≤ N') :
    L = L' := by
  obtain ⟨t,rfl,hb⟩ := h.boundary hn
  obtain ⟨s,rfl,hb'⟩ := h'.boundary hn'
  rw [hb.unique hb']

end

end Collatz.Opening
