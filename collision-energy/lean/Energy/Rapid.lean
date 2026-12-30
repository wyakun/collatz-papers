module

public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! All inverse powers, including after taking absolute tails. -/

namespace Energy
open Finset Filter Topology
noncomputable section

def scale (n : ℕ) : ℝ := n + (1 : ℝ)

lemma scale_one (n : ℕ) : 1 ≤ scale n := by simp [scale]

lemma scale_pos (n : ℕ) : 0 < scale n := one_pos.trans_le (scale_one n)

lemma scale_mono : Monotone scale := by
  intro i j h
  simp only [scale]
  exact add_le_add_left (Nat.cast_le.mpr h) _

def Rapid (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| * scale n ^ k ≤ C

def tail (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑' i : ℕ, |f (i+n)|

theorem tail_nonneg (f : ℕ → ℝ) (n : ℕ) : 0 ≤ tail f n :=
  tsum_nonneg fun _ => abs_nonneg _

namespace Rapid
variable {f g : ℕ → ℝ}

theorem of_le (hg : Rapid g) (h : ∀ n, |f n| ≤ |g n|) : Rapid f := by
  intro k
  obtain ⟨C,hC,hg⟩ := hg k
  exact ⟨C,hC,fun n => (mul_le_mul_of_nonneg_right (h n)
    (pow_nonneg (scale_pos n).le k)).trans (hg n)⟩

theorem add (hf : Rapid f) (hg : Rapid g) : Rapid (fun n => f n + g n) := by
  intro k
  obtain ⟨C,hC,hf⟩ := hf k
  obtain ⟨D,hD,hg⟩ := hg k
  refine ⟨C+D,add_nonneg hC hD,fun n => ?_⟩
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (scale_pos n).le k)).trans
  rw [add_mul]
  exact add_le_add (hf n) (hg n)

theorem mul_left (hf : Rapid f) (a : ℝ) : Rapid (fun n => a * f n) := by
  intro k
  obtain ⟨C,hC,hf⟩ := hf k
  refine ⟨|a| * C,by positivity,fun n => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf n) (abs_nonneg _)

theorem shift (hf : Rapid f) (a : ℕ) : Rapid (fun n => f (n+a)) := by
  intro k
  obtain ⟨C,hC,hf⟩ := hf k
  exact ⟨C,hC,fun n => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_pos n).le
    (scale_mono (Nat.le_add_right n a)) k) (abs_nonneg _)).trans (hf _)⟩

theorem weighted (hf : Rapid f) (k : ℕ) :
    Summable (fun n => |f n| * scale n ^ k) := by
  obtain ⟨C,_,h⟩ := hf (k+2)
  have hs : Summable (fun n => 1 / scale n ^ 2) := by
    simpa [scale] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)))
  apply (hs.mul_left C).of_norm_bounded
  intro n
  have hp := scale_pos n
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |f n| * scale n ^ k),
    ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
  exact h n

theorem summable (hf : Rapid f) : Summable f := by
  apply (hf.weighted 0).of_norm_bounded
  intro n
  simp

theorem tends (hf : Rapid f) : Tendsto f atTop (𝓝 0) :=
  hf.summable.tendsto_atTop_zero

theorem absoluteTail (hf : Rapid f) : Rapid (tail f) := by
  intro k
  let g (i : ℕ) := |f i| * scale i ^ k
  have hp (i : ℕ) : 0 ≤ g i :=
    mul_nonneg (abs_nonneg _) (pow_nonneg (scale_pos i).le k)
  have hs : Summable g := hf.weighted k
  refine ⟨∑' i, g i, tsum_nonneg hp, fun n => ?_⟩
  rw [abs_of_nonneg (tail_nonneg f n), tail, ← tsum_mul_right]
  have hn := (summable_nat_add_iff n).mpr hf.summable.abs
  apply le_trans (Summable.tsum_le_tsum (g := fun i => g (i+n)) ?_
    (hn.mul_right _) ((summable_nat_add_iff n).mpr hs))
  · exact le_trans (le_add_of_nonneg_left (sum_nonneg fun i _ => hp i))
      (hs.sum_add_tsum_nat_add n).le
  intro i
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_pos n).le
    (scale_mono (Nat.le_add_left n i)) k) (abs_nonneg _)

theorem tail_split (hf : Rapid f) (n : ℕ) :
    |f n| + tail f (n+1) = tail f n := by
  have h := ((summable_nat_add_iff n).mpr hf.summable.abs).sum_add_tsum_nat_add 1
  simpa only [sum_range_one, zero_add, Nat.add_assoc, Nat.add_comm 1 n, tail] using h

theorem sum_block (hf : Rapid f) (n k : ℕ) :
    ∑ i ∈ range k, |f (n+i)| ≤ tail f n := by
  have h := ((summable_nat_add_iff n).mpr hf.summable.abs).sum_le_tsum
    (range k) (fun i _ => abs_nonneg _)
  simpa only [tail, Nat.add_comm n] using h

theorem remainder (hf : Rapid f) :
    Rapid (fun n => ∑ i ∈ range n, f i - ∑' i, f i) := by
  apply hf.absoluteTail.of_le
  intro n
  have h := hf.summable.sum_add_tsum_nat_add n
  rw [show (∑ i ∈ range n, f i) - ∑' i, f i = -(∑' i : ℕ, f (i+n)) by linarith,
      abs_neg, abs_of_nonneg (tail_nonneg _ _)]
  have he := norm_tsum_le_tsum_norm (f := fun i => f (i+n))
    (by simpa only [Real.norm_eq_abs] using (summable_nat_add_iff n).mpr hf.summable.abs)
  simpa only [Real.norm_eq_abs, tail] using he

end Rapid
end
end Energy

/-! One-sided geometric majorants for nonnegative quantities. -/

namespace Energy
noncomputable section
open Filter Topology Real

def Fast (f : ℕ → ℝ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n, f n ≤ C*q^n

namespace Fast
variable {f g : ℕ → ℝ}

theorem of_le (hg : Fast g) (h : ∀ n, f n ≤ g n) : Fast f := by
  obtain ⟨q,hq,hu,C,hC,hg⟩ := hg
  exact ⟨q,hq,hu,C,hC,fun n => (h n).trans (hg n)⟩

theorem geom {q : ℝ} (hq : 0 < q) (hu : q < 1) : Fast (fun n => q^n) :=
  ⟨q,hq,hu,1,zero_le_one,fun _ => le_of_eq (one_mul _).symm⟩

theorem add (hf : Fast f) (hg : Fast g) : Fast (fun n => f n + g n) := by
  obtain ⟨q,hq,hu,C,hC,hf⟩ := hf
  obtain ⟨r,hr,hv,D,hD,hg⟩ := hg
  refine ⟨max q r,hq.trans_le (le_max_left _ _),max_lt hu hv,C+D,add_nonneg hC hD,fun n => ?_⟩
  rw [add_mul]
  exact add_le_add ((hf n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq.le (le_max_left _ _) n) hC))
    ((hg n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_max_right _ _) n) hD))

theorem const_mul (hf : Fast f) {c : ℝ} (hc : 0 ≤ c) :
    Fast (fun n => c * f n) := by
  obtain ⟨q,hq,hu,C,hC,hf⟩ := hf
  refine ⟨q,hq,hu,c*C,mul_nonneg hc hC,fun n => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf n) hc

theorem root (hf : Fast f) : Fast (fun n => √(f n)) := by
  obtain ⟨q,hq,hu,C,hC,hf⟩ := hf
  refine ⟨√q, sqrt_pos_of_pos hq,(Real.sqrt_lt hq.le zero_le_one).mpr (by simpa using hu),√C,sqrt_nonneg _,fun n => ?_⟩
  apply (sqrt_le_sqrt (hf n)).trans
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by rw [mul_pow,pow_right_comm _ n 2,sq_sqrt hC,sq_sqrt hq.le]⟩

theorem linear (hf : Fast f) : Fast (fun n => (n:ℝ) * f n) := by
  obtain ⟨q,hq,hu,C,hC,hf⟩ := hf
  obtain ⟨r,hr,h1⟩ := exists_between hu
  have hp := hq.trans hr
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_nonneg hq.le hp.le)
    ((div_lt_one hp).mpr hr)
  obtain ⟨D,hD⟩ := hh.bddAbove_range
  have hd (n : ℕ) : (n:ℝ) * (q/r)^n ≤ D := by simpa using hD (Set.mem_range_self n)
  have hd0 : 0 ≤ D := by simpa using hd 0
  refine ⟨r,hp,h1,C*D,mul_nonneg hC hd0,fun n => ?_⟩
  apply (mul_le_mul_of_nonneg_left (hf n) (Nat.cast_nonneg n)).trans
  have ht := hd n
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at ht
  linarith [mul_le_mul_of_nonneg_left ht hC]

theorem affine (hf : Fast f) {a : ℝ} (ha : 0 ≤ a) :
    Fast (fun n => ((n:ℝ)+a) * f n) := by
  simpa only [add_mul] using hf.linear.add (hf.const_mul ha)

end Fast
end
end Energy
