module

public import Weights.Cells

/-! Summing the even steps gives a potential on one-bit states. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
namespace Grid

def base (d : Data) (r : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 128 then (V d.v (idx x) r:ℝ) else 1-A/x

def gate (d : Data) (r : ℕ) (x : ℝ) : ℝ :=
  if pass r x then base d r x else 0

def series (d : Data) (r : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (1-Rates.slope)^k * gate d (half^[k] r) (x/2^k)

def U (d : Data) (r : ℕ) (x : ℝ) := ∑' k, series d r x k
def cost (d : Data) (r : ℕ) (x : ℝ) := x^p*U d r x

variable {i j k r : ℕ} {x : ℝ} {d : Data}

lemma V_eq (d : Data) (i r : ℕ) : (V d.v i r:ℝ) = (d.v i (r%mod12):ℝ)/val := by
  simp [V]

lemma gate_bounds (h : Valid d) (r : ℕ) (x : ℝ) : 0 ≤ gate d r x ∧ gate d r x ≤ 3 := by
  unfold gate
  split
  · rename_i ha
    unfold base
    split
    · rename_i hc
      have hv := h.size _ (in_cell ha.floor hc).1 _ (reduce_unit _ ha.2.1)
      rw [V_eq,div_le_iff₀ val_pos]
      exact ⟨by positivity,by exact_mod_cast hv.2.le⟩
    · rename_i hb
      rw [sub_nonneg,div_le_iff₀ ha.pos,sub_le_iff_le_add',← sub_le_iff_le_add,
        le_div_iff₀ ha.pos]
      unfold A
      constructor <;> linarith
  · norm_num

lemma series_nn (h : Valid d) (r : ℕ) (x : ℝ) (k : ℕ) : 0 ≤ series d r x k :=
  mul_nonneg (pow_nonneg slope_bias.compl.1.le _) (gate_bounds h _ _).1

lemma series_le (h : Valid d) (r : ℕ) (x : ℝ) (k : ℕ) :
    series d r x k ≤ (1-Rates.slope)^k * 3 :=
  mul_le_mul_of_nonneg_left (gate_bounds h _ _).2 (pow_nonneg slope_bias.compl.1.le _)

lemma geometric : Summable (fun k : ℕ => (1-Rates.slope)^k) :=
  summable_geometric_of_lt_one slope_bias.compl.1.le slope_bias.compl.2

lemma series_sum (h : Valid d) (r : ℕ) (x : ℝ) : Summable (series d r x) :=
  Summable.of_nonneg_of_le (series_nn h r x) (series_le h r x) (geometric.mul_right 3)

lemma U_bounds (h : Valid d) (r : ℕ) (x : ℝ) : 0 ≤ U d r x ∧ U d r x ≤ rho*3 := by
  refine ⟨tsum_nonneg (series_nn h r x),?_⟩
  refine le_trans ((series_sum h r x).tsum_le_tsum (series_le h r x) (geometric.mul_right 3)) ?_
  rw [tsum_mul_right,tsum_geometric_of_lt_one slope_bias.compl.1.le slope_bias.compl.2,
    sub_sub_cancel,rho]

lemma U_rec (h : Valid d) (r : ℕ) (x : ℝ) :
    U d r x = gate d r x + (1-Rates.slope)*U d (half r) (x/2) := by
  unfold U
  rw [(series_sum h r x).tsum_eq_zero_add,← tsum_mul_left]
  congr 1
  · simp [series]
  apply tsum_congr
  intro k
  simp only [series,iterate_succ_apply,pow_succ',div_div,mul_assoc]

lemma U_exact (d : Data) (r N : ℕ) (x : ℝ) (hx : x ≤ 1/4 * 2^N) :
    U d r x = ∑ k ∈ range N, series d r x k := by
  apply tsum_eq_sum
  intro k hk
  have hk' : N ≤ k := by simpa using hk
  have h : x/2^k ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr
    (hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk') (by norm_num)))
  rw [series,gate,ite_eq_right fun e => h.not_gt e.floor,mul_zero]

end Grid

end
end Collatz.Weights
