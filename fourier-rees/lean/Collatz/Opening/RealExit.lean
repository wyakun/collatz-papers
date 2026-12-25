module

public import Collatz.Opening.Iteration

/-!
# A real exit requires more than one success per pair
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

def divides (L u e : ℕ) (k : ℤ) := (4:ℤ)^L ∣ numerator (3^u) (2^e) k

/-- Staying on the real branch until a first white requires more than
one success per pair on average. -/
theorem First.many (h : First (grid u e x) k L) (hl : 0 < L)
    (hd : divides L u e k) : L < ones x (2*L) := by
  have hd' : (4:ℤ)^L ∣ (grid u e x).num k 0 := by rw [origin]; exact hd
  obtain ⟨w,hw⟩ := RealGrid.lift_exists hd' le_rfl
  have he := hw.away.mpr h.white 0
  rw [Int.cast_zero,sub_zero,RealGrid.raw,RealGrid.amplify,abs_mul,
    abs_of_pos (by positivity : 0 < (3:ℝ)^ones x (2*L)/4^L)] at he
  have hh := RunCost.black_small (g:=grid u e x) (δ:=δ) (k:=k) (j:=0)
    (Bool.eq_false_iff.mpr (h.black _ hl))
  rw [RealGrid.phase_zero] at hh
  by_contra! hs
  have ha : (3:ℝ)^ones x (2*L)/4^L ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hs).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  exact (he.not_ge ((mul_le_of_le_one_right (abs_nonneg _) ha).trans hh))

def boost (L : ℕ) := (10/9:ℝ)^index L

lemma boost_pos (L : ℕ) : 0 < boost L := by rw [boost]; positivity

lemma boost_eq (L : ℕ) : exp (slope*units L) = (10/9:ℝ)*boost L := by
  rw [units,mul_add,mul_one,add_comm,exp_add,boost,mul_comm slope,exp_nat_mul,
    slope,exp_log (by norm_num)]

lemma boost_le (L : ℕ) : boost L ≤ exp ((L:ℝ)/8) := by
  have hh : (index L:ℝ) ≤ L := by exact_mod_cast index_bound L
  have h : slope*(index L:ℝ) ≤ L/8 := by
    linarith only [hh,mul_le_mul_of_nonneg_right slope_le (Nat.cast_nonneg (α:=ℝ) (index L))]
  apply le_trans _ (exp_le_exp.mpr h)
  rw [mul_comm,exp_nat_mul,slope,exp_log (by norm_num),boost]

end

end Collatz.Opening
