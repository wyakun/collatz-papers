module

public import Collatz.SparseBlocks.Sizes

/-!
# Comparing neighboring powers of three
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

variable {K N t u e a b : ℕ} {k : ℤ} {y : Bits N}

lemma Dark.down (h : Dark K (u-a) e k y t) (hn : 2*t ≤ N)
    (hba : b ≤ a+2*period K) :
    100000*|(grid (u-a) e y).num k (t-1)| ≤ (grid (u-b) e y).A (t-1) := by
  have hm : (grid (u-a) e y).A (t-1) ≤ (grid (u-b) e y).A (t-1) * 4^(tail K-1) := by
    let q := ones y (2*(t-1))
    change (3:ℤ)^(u-a-q) ≤ 3^(u-b-q)*4^(tail K-1)
    calc
      _ ≤ (3:ℤ)^((u-b-q)+(2*period K+2*K)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_left (decay K) (by positivity)
  exact le_of_mul_le_mul_right ((h.shrink hn).trans hm) (by positivity)

lemma same_mod {g g' : Grid} {j : ℕ} (ha : g'.A j ∣ g.A j)
    (hc : g.C j = g'.C j) (k : ℤ) :
    g.num k j ≡ g'.num k j [ZMOD g'.A j] := by
  have hl : g.C j * g.num k j ≡ k [ZMOD g.A j] := Collatz.Subspace.numerator_mod (g.powers j j) _
  have hr : g'.C j * g'.num k j ≡ k [ZMOD g'.A j] :=
    Collatz.Subspace.numerator_mod (g'.powers j j) _
  rw [hc] at hl
  have he := ((hl.of_dvd ha).trans hr.symm).cancel_left_div_gcd (g'.powers j j).pos.1
  simpa [(g'.powers j j).coprime] using he

lemma mod_eq {x y m : ℤ} (hm : 0 < m) (hx : 100000*|x| ≤ m)
    (hy : 100000*|y| ≤ m) (he : x ≡ y [ZMOD m]) : x = y := by
  have hs : |y-x| < m := by linarith only [abs_sub y x,hx,hy,hm]
  by_contra hn
  apply hs.not_ge
  apply Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))
  rcases abs_choice (y-x) with h|h <;> rw [h]
  · exact Int.modEq_iff_dvd.mp he
  exact dvd_neg.mpr (Int.modEq_iff_dvd.mp he)

end

end Collatz.SparseBlocks
