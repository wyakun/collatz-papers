module

public import Weights.Potential

/-! Every surviving successor is paid for by an entry of the finite certificate. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
namespace Grid

def bump (x : ℝ) := 1+1/(3*x)
def jump (x : ℝ) (k : ℕ) := ((3*x+1)/2)/2^k

variable {r i j k : ℕ} {x : ℝ} {d : Data}

lemma jump_mono (k : ℕ) : StrictMono (fun x => jump x k) := by
  intro x y h
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

lemma jump_eq (i k : ℕ) : jump (tv i) k = (ceiling i (k+1):ℝ) := by
  simp [jump,ceiling,tv,pow_succ',div_div]

lemma bump_one (h : 0 < x) : 1 ≤ bump x := by
  unfold bump
  exact le_add_of_nonneg_right (by positivity)

lemma bump_pos (h : 0 < x) : 0 < bump x := zero_lt_one.trans_le (bump_one h)

lemma coeff_bound (hd : Valid d) (hi : inside i x) (hk : k < 10) :
    Rates.slope * (1-Rates.slope)^k * bump x ^ p ≤ (d.mul i k:ℝ)/den := by
  have hx := tv_pos (i-1)
  have hg := slope_bias.compl.1
  have hs := slope_bias.1
  have hq : 0 < (pu:ℝ)/den * ((gu:ℝ)/den)^k :=
    mul_pos (hs.trans width.2) (pow_pos (hg.trans_le gamma_le) _)
  have hm : bump x ≤ bump (tv (i-1)) :=
    add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hi.2.1.le (by norm_num))) _
  have e := Rat.cast_le (K := ℝ) |>.mpr (hd.coeff i hi.1 k hk)
  push_cast at e
  have he : bump (tv (i-1))^41 ≤
      ((d.mul i k:ℝ)/den / ((pu:ℝ)/den*((gu:ℝ)/den)^k))^84 := by
    rw [div_pow,le_div_iff₀ (pow_pos hq _),mul_comm]
    exact e
  have h₁ := one_cost _ (bump_one hx) (div_nonneg (by positivity) hq.le) he
  rw [le_div_iff₀ hq,mul_comm] at h₁
  refine le_trans ?_ h₁
  have hb := bump_pos (hx.trans hi.2.1)
  exact mul_le_mul (mul_le_mul width.2.le (pow_le_pow_left₀ hg.le gamma_le _)
    (by positivity) (hs.trans width.2).le)
    (rpow_le_rpow hb.le hm p_bias.1.le) (by positivity) hq.le

lemma gate_le (hd : Valid d) (hi : inside i x) (hr : unit r) (hk : k < 10) :
    gate d (target r k) (jump x k) ≤ (d.edge i r k:ℝ)/val := by
  unfold gate
  split
  · rename_i ha
    have hj := (jump_mono k).monotone hi.2.2
    have hl := jump_mono k hi.2.1
    change jump x k ≤ jump (tv i) k at hj
    change jump (tv (i-1)) k < jump x k at hl
    rw [jump_eq] at hj hl
    have hc : (d.lower 13 (target r k):ℚ)/cutoff < ceiling i (k+1) := by
      apply (Rat.cast_lt (K := ℝ)).mp
      rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
      exact (lower_bound hd le_rfl ha.1).trans_lt (ha.2.2.trans_le hj)
    unfold base
    split
    · rename_i hy
      have hh := in_cell ha.floor hy
      have he := hd.low i hi.1 r hr k hk hc _ hh.1
        ((Rat.cast_lt (K := ℝ)).mp (hh.2.1.trans_le hj))
        ((Rat.cast_lt (K := ℝ)).mp (hl.trans_le hh.2.2))
      rw [V_eq]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) val_pos.le
    · rename_i hy
      have hu : 128 < ceiling i (k+1) := by exact_mod_cast (lt_of_not_ge hy).trans_le hj
      have he := (Rat.cast_le (K := ℝ)).mpr (hd.high i hi.1 r hr k hk hc hu)
      push_cast at he hj
      apply le_trans _ he
      exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num [A]) ha.pos hj) _
  · positivity

lemma paid (hd : Valid d) (hi : inside i x) (hr : unit r) (hk : k < 10) :
    Rates.slope * bump x ^ p * series d (child r true) ((3*x+1)/2) k ≤
      (d.mul i k * d.edge i r k:ℕ) / ((den:ℝ)*val) := by
  have hg := slope_bias.compl.1
  have hs := slope_bias.1
  have hb := bump_pos ((tv_pos _).trans hi.2.1)
  rw [Nat.cast_mul,← div_mul_div_comm]
  unfold series
  rw [← mul_assoc,mul_right_comm Rates.slope]
  exact mul_le_mul (coeff_bound hd hi hk) (gate_le hd hi hr hk)
    (gate_bounds hd _ _).1 (by positivity)

lemma grid_cost (hd : Valid d) (hi : inside i x) (hr : r%3 ≠ 0) (hu : x ≤ 128) :
    Rates.slope * bump x ^ p * U d (child r true) ((3*x+1)/2) + 1/((den:ℝ)*val) ≤
      base d r x := by
  have hq := reduce_unit _ hr
  rw [base,ite_eq_left hu,hi.index,V_eq,← child_reduce r,U_exact d _ 10 _ (by linarith),
    mul_sum]
  apply le_trans (add_le_add_left (sum_le_sum fun k hk =>
    paid hd hi hq (mem_range.mp hk)) _)
  rw [← sum_div,← add_div,div_le_div_iff₀ (mul_pos den_pos val_pos) val_pos]
  have hgap := Nat.succ_le_of_lt (hd.gap i hi.1 _ hq)
  have hg : (∑ k ∈ range 10, ((d.mul i k * d.edge i (r%mod12) k:ℕ):ℝ)) + 1 ≤
      (den:ℝ)*d.v i (r%mod12) := by exact_mod_cast hgap
  convert mul_le_mul_of_nonneg_right hg val_pos.le using 1
  ring

end Grid

end
end Collatz.Weights
