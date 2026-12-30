import Energy.Rows.Table
import TaoCollatz.Syracuse.SyracRV
import Energy.Averages
import Energy.Squares
import TaoCollatz.Sec6.MixingFromDecay

/-!
# The geometric offset as a probability mass function

The dependency defines the offset by a sum of random variables with
i.i.d. geometric gaps. Its finite recursion agrees with our rational table,
including the level-zero row and the normalisation per residue.
-/

namespace Energy
open Finset TaoCollatz

lemma prob_cycle (d v : ℕ) :
    prob (d+1) v = (1-(1/2:ℝ)^(2*3^d))⁻¹ *
      ∑ j ∈ range (2*3^d), geometric (prob d) v j := by
  rw [Nat.mul_comm 2 (3^d)]
  change _ = (1-(1/2:ℝ)^cycleLength d)⁻¹ * ∑ j ∈ range (cycleLength d), _
  rw [geometric_sum,congr_periodic (prob_periodic _) (cycle_close d v)]
  have hp := sub_pos.mpr (pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (length_pos d).ne')
  field_simp

theorem syracZ_eq (d : ℕ) (x : ZMod (3^d)) :
    (syracZ d) x = ENNReal.ofReal (prob d x.val) := by
  induction d with
  | zero =>
    rw [prob_zero, ENNReal.ofReal_one, ← (syracZ 0).tsum_coe]
    symm
    apply tsum_eq_single
    intro y h
    have : Subsingleton (ZMod (3^0)) := by simp only [pow_zero]; infer_instance
    exact (h (Subsingleton.elim _ _)).elim
  | succ d ih =>
    have hp : 0 < 1-(1/2:ℝ)^(2*3^d) := sub_pos.mpr (pow_lt_one₀ (by norm_num)
      (by norm_num) (by positivity))
    have hg (j : ℕ) : 0 ≤ geometric (prob d) x.val j := by
      unfold geometric
      apply mul_nonneg (by positivity)
      split
      · exact prob_nonneg _ _
      exact le_rfl
    have hhalf : ENNReal.ofReal (1/2:ℝ) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [syracZ_recursion,prob_cycle,ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
      ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num),hhalf, ENNReal.ofReal_sum_of_nonneg (fun j _ => hg j)]
    congr 1
    symm
    refine sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
    · simp only [mem_range,mem_Icc]; omega
    · intros; omega
    · intro a ha
      simp only [mem_Icc] at ha
      exact ⟨a-1,mem_range.mpr (by omega),by omega⟩
    · intro j _
      rw [geometric,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),hhalf]
      split
      · rw [ih,ZMod.val_natCast,(prob_periodic _).map_mod_nat]
      · simp

theorem prob_syracZ (d : ℕ) (x : ZMod (3^d)) :
    ((syracZ d) x).toReal = prob d x.val := by
  rw [syracZ_eq,ENNReal.toReal_ofReal (prob_nonneg _ _)]

end Energy

/-! Changing to probability masses and summing over `ZMod` costs no factor of two. -/

namespace Energy
open TaoCollatz

theorem oscill_masses (n : ℕ) :
    oscill n = ∑ Y : ZMod (3^(n+1)), |((syracZ (n+1)) Y).toReal -
      (3:ℝ)^((n:ℤ)-((n+1:ℕ):ℤ)) *
        ((syracZ n) (ZMod.castHom (pow_dvd_pow 3 n.le_succ) (ZMod (3^n)) Y)).toReal| := by
  rw [oscill,mean_residues,Finset.sum_div]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [prob_syracZ,prob_syracZ,value_reduce (prob_periodic n) _ n.le_succ,
    show (n:ℤ)-((n+1:ℕ):ℤ) = -1 by omega, zpow_neg_one, prob, prob, rowDiff]
  rw [← abs_of_pos (by positivity : (0:ℝ)<3^(n+1)),← abs_div]
  congr 1
  rw [abs_of_pos (by positivity : (0:ℝ)<3^(n+1)),pow_succ (3:ℝ)]
  field_simp

theorem adjacent_rapid
    (bound : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      oscill n ≤ C * (n:ℝ) ^ (-A)) : Mixing := by
  intro k
  obtain ⟨C,hC,h⟩ := bound ((k+1:ℕ):ℝ) (by positivity)
  refine ⟨max (oscill 0) (C*2^k),le_trans (oscill_nonneg _) (le_max_left _ _),fun n => ?_⟩
  rw [abs_of_nonneg (oscill_nonneg _)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [scale]
  apply le_trans _ (le_max_right _ _)
  have hb := h n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv] at hb
  have hpow := (le_div_iff₀ (by positivity)).mp hb
  calc
    _ ≤ oscill n * (2*(n:ℝ))^k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (scale_pos n).le (by unfold scale; linarith) k) (oscill_nonneg _)
    _ = (oscill n * (n:ℝ)^k) * 2^k := by rw [mul_pow]; ring
    _ ≤ C * 2^k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn' k.le_succ) (oscill_nonneg _)) hpow

end Energy

/-! Adjacent fine-scale mixing, from Morris's proof of Tao's Proposition 1.14. -/

namespace Energy
open TaoCollatz

theorem verified_mixing : Mixing := by
  apply adjacent_rapid
  intro A hA
  obtain ⟨C,hC,h⟩ := fine_scale_mixing A hA
  refine ⟨C,hC,fun n hn => ?_⟩
  have hb := h (n+1) n n.le_succ hn
  rw [osc_syracZ_eq_l1_lift] at hb
  rw [oscill_masses]
  exact hb

end Energy
