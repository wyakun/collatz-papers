module

public import Collatz.Sliding.Visible

/-!
# The cost of one scale on a fixed word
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

variable {u e t t' K H m D N : ℕ} {k : ℤ} {x : Bits N} {p : ℝ}

def weight (p : ℝ) (K : ℕ) := p*((K:ℝ)+1)*size p K/span K

lemma weight_pos (hp : Bias p) (K : ℕ) : 0 < weight p K := by
  have := hp.1
  have := size_pos p K
  have := span_pos K
  rw [weight]
  positivity

lemma untwist (hp : Bias p) (K : ℕ) {A B U V : ℝ}
    (ha : span K*A ≤ (size p K:ℝ)+U) (hb : V ≤ 2*(span K:ℝ)*B) :
    bonus*p*(((K:ℝ)+1)*A) - 2*p*B*(((K:ℝ)+1)*rate K) ≤
      weight p K * ((bonus*U-rate K*V)/size p K) + bonus*weight p K := by
  have hs : 0 < (span K:ℝ) := by exact_mod_cast span_pos K
  have hz : 0 < (size p K:ℝ) := by exact_mod_cast size_pos p K
  have h₁ := mul_le_mul_of_nonneg_left ha (by norm_num [bonus] : 0 ≤ bonus)
  have h₂ := mul_le_mul_of_nonneg_left hb (rate_pos K).le
  have he : (span K:ℝ) * (bonus*A - 2*B*rate K) ≤
      (bonus*U-rate K*V) + bonus*size p K := by linarith only [h₁,h₂]
  have hx := mul_le_mul_of_nonneg_left he hp.1.le
  rw [weight,show p*((K:ℝ)+1)*size p K/span K * ((bonus*U-rate K*V)/size p K) =
    p*((K:ℝ)+1)*(bonus*U-rate K*V)/span K by field_simp]
  field_simp
  linarith only [hx]

theorem individual (hp : Bias p) (K H u e : ℕ) (k : ℤ) (x : Bits N)
    (hd : 2*H ≤ D) (hn : 2*D ≤ N) :
    bonus*p*(((K:ℝ)+1)*number K H u e k x) -
      2*p*seen (grid u e x) k D*(((K:ℝ)+1)*rate K) ≤
    weight p K * average p K D u e k x + bonus*weight p K := by
  rw [average_eq]
  exact untwist hp K (targets p K H u e k x hd hn) (visibility p K D u e k x hn)

end

end Collatz.Sliding
