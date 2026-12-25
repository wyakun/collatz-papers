module

public import Collatz.SparseBlocks.Agree

/-!
# One affine digit test on all nearby totals
-/

@[expose] public section

namespace Collatz.SparseBlocks

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {K N t u e a j : ℕ} {k : ℤ} {y : Bits N}

def past (y : Bits N) (t : ℕ) := ones y (2*(t-1))

def later (y : Bits N) (t j : ℕ) := ones y (2*(t+j)) - ones y (2*t)

lemma after_bound (h : Dark K (u-a) e k y t) (hn : 2*(tail K+span K+K) ≤ N)
    (hj : j ≤ K) : later y t j ≤ 2*K := by
  have ht := h.stop
  have := BinaryExit.letters_bound y (s:=2*t) (m:=2*(t+j)) (by omega) (by omega)
  unfold later
  omega

lemma after_mod (h : Dark K (u-a) e k y t) (j : ℕ) :
    (segment (grid (u-a) e y) (t-1)).A (0+1+j) =
      (3:ℤ)^(u-past y t-(a+later y t j)) := by
  have ht := h.pos
  have hp := tail_pos K
  have he : past y t = ones y (2*t) := h.constant (by omega) (by omega)
  change (3:ℤ)^(u-a-ones y (2*(t-1+(0+1+j)))) = _
  rw [show t-1+(0+1+j)=t+j by omega,he,later]
  have := Exchange.ones_mono y (show 2*t ≤ 2*(t+j) by omega)
  congr 1
  omega

lemma test_white (h : Trigger K (u-a) e k y t)
    (hn : 2*(tail K+span K+K) ≤ N)
    {z : ℕ} (hz : (4:ℤ)^(K+1) ∣ (grid (u-a) e y).num k (t-1) + 3^(u-past y t)*(z:ℤ))
    (hj : j ≤ K) (hi : Digits.success δ (Digits.query z (later y t j) j a)) :
    White (grid (u-a) e y) k (t+j) := by
  let g := grid (u-a) e y
  have ht := h.stop
  have ht' := h.pos
  have h₁ : (segment g (t-1)).num k 0 = 4^0 * g.num k (t-1) := by
    rw [pow_zero,one_mul]; rfl
  have h₂ : g.num k (t-1) ≠ 0 := fun he => h.unit (by rw [he];simp)
  have h₃ := BinaryExit.white_of_hit (g:=segment g (t-1)) (fun i => gain y (u-a) e (t-1+i)) h₁ h₂ hz hj
    (after_mod h.toDark j) (after_bound h.toDark hn hj) (h.tiny (by omega)) hi
  change White g k (t-1+(0+1+j)) at h₃
  rwa [show t-1+(0+1+j)=t+j by omega] at h₃

end

end Collatz.SparseBlocks
