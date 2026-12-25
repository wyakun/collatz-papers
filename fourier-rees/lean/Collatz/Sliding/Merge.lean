module

public import Collatz.Sliding.Jensen

/-!
# The exponential moment of the full sliding-window cost
-/

@[expose] public section

namespace Collatz.Sliding

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks NearbyTotals

noncomputable section

variable {p : ℝ} {N M D H : ℕ}

theorem mix (hp : Bias p) (T : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → Bits N → ℝ)
    (g : Bits N → ℝ) {C : ℝ} (hc : 0 < C)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hs : (∑ i ∈ T, w i) ≤ C)
    (hg : ∀ x, g x ≤ ∑ i ∈ T, w i * f i x)
    (hf : ∀ i ∈ T, E p (fun x => exp (f i x)) ≤ 1) :
    E p (fun x => exp (g x/C)) ≤ 1 := by
  apply le_of_mul_le_mul_left _ hc
  rw [← E_mul]
  refine le_trans (E_mono hp fun x =>
    jensen hc T w (fun i => f i x) hw hs (hg x)) ?_
  rw [E_add,E_const,E_sum]
  have h (i : ℕ) (hi : i ∈ T) : E p (fun x => w i * exp (f i x)) ≤ w i := by
    rw [E_mul]
    exact mul_le_of_le_one_right (hw i hi) (hf i hi)
  exact (add_le_add le_rfl (sum_le_sum h)).trans_eq (by ring)

theorem estimate (hp : Bias p) (hp' : p ≤ 1/2) (M H u e : ℕ) (k : ℤ)
    (hd : 2*H ≤ D) (hn : 2*D ≤ N) :
    E p (fun x : Bits N => exp (bill p M H D u e k x/20)) ≤ 1 :=
  mix hp (scales p M) (weight p) (fun K => average p K D u e k)
    (bill p M H D u e k) (by norm_num) (fun _ _ => (weight_pos hp _).le)
    (weight_sum hp M) (fun x => aggregate hp M H u e k x hd hn)
    (fun K _ => moment hp hp' K D u e k hn)

end

end Collatz.Sliding
