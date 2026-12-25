module

public import Collatz.SparseBlocks.Recent

/-!
# The first white test as a divisibility test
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

variable {K N t u e : ℕ} {k : ℤ} {y : Bits N}

lemma Dark.vanish (h : Dark K u e k y t) (hd : 4 ∣ (grid u e y).num k (t-1)) :
    (grid u e y).carry k (t-1) = 0 := by
  have h₁ : 4 ∣ (grid u e y).A t * (grid u e y).carry k (t-1) := by
    rw [h.step]
    exact dvd_sub (dvd_mul_right _ _) hd
  have hc : Int.gcd 4 ((grid u e y).A t) = 1 :=
    (BinaryExit.copowers 1 (u-ones y (2*t))).coprime
  have he := Int.dvd_of_dvd_mul_right_of_gcd_one h₁ hc
  have hs := h.small
  rw [abs_lt] at hs
  omega

lemma Dark.no_exit (h : Dark K u e k y t) (hd : 4 ∣ (grid u e y).num k (t-1)) :
    ¬White (grid u e y) k t := by
  have ht := h.pos
  have hl := tail_pos K
  have hh := h.step
  rw [h.vanish hd,mul_zero] at hh
  have hb := black_bound (h.black (t-1) (by omega))
  rw [h.modulus (by omega) (by omega),← sub_eq_zero.mp hh.symm,abs_mul] at hb
  have ha : (0:ℝ) < (grid u e y).A t := by exact_mod_cast ((grid u e y).powers t t).pos.1
  rw [White,whiteAt,decide_eq_true_eq,not_lt,phase,abs_div,abs_of_pos ha,
    Precision.δ,div_le_div_iff₀ ha (by norm_num),one_mul]
  have h' : |(grid u e y).num k t| * 100000 ≤ (grid u e y).A t := by
    norm_num at hb
    linarith only [hb,abs_nonneg ((grid u e y).num k t)]
  exact_mod_cast h'

lemma Dark.exit (h : Dark K u e k y t) (hn : 2*(t+1) ≤ N)
    (hd : ¬4 ∣ (grid u e y).num k (t-1)) : White (grid u e y) k t := by
  by_contra hw
  have ht := h.pos
  have hb (j : ℕ) (hj : j ≤ t) : ¬White (grid u e y) k j := by
    rcases hj.eq_or_lt with he|hl
    · rwa [he]
    exact h.black j hl
  have h₁ := (Exchange.short y u e hn).valid (show δ < 1/18 by norm_num [Precision.δ]) k
  have he := h₁.black (t-1) (by omega)
    (by simpa [White] using hb (t-1) (by omega)) (by simpa [White] using hb (t-1+1) (by omega))
  have hs := h.step
  rw [he,mul_zero] at hs
  exact hd ⟨_,(sub_eq_zero.mp hs.symm).symm⟩

end

end Collatz.SparseBlocks
