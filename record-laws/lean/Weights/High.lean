module

public import Weights.Low

/-! A single dyadic band controls the whole unbounded tail. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
namespace Grid
variable {r i k : ℕ} {x : ℝ} {d : Data}

lemma gate_band (hi : inside i x) (hk : k*128 < i) (r : ℕ) (d : Data) :
    gate d (half^[k] r) (x/2^k) ≤ (V d.v (i-k*128) (half^[k] (r%mod12)):ℝ) := by
  have h := hi.shrink hk
  have hu := h.2.2.trans ((tv_mono.monotone h.1.2).trans_eq tv_last)
  rw [gate,base,ite_eq_left hu,h.index,V_eq,V_eq,many_reduce]
  split
  · exact le_rfl
  · positivity

lemma band_bound (hd : Valid d) (hr : r%3 ≠ 0) (hl : 64 < x) (hu : x ≤ 128) :
    U d r x ≤ rho-B/x := by
  let i := idx x
  have hi : inside i x := in_cell (by linarith) hu
  have ht : 1024 < i := tv_mono.lt_iff_lt.mp (tv_half.trans_lt (hl.trans_le hi.2.2))
  have hc := (Rat.cast_le (K := ℝ)).mpr (hd.cap i ht hi.1.2 _ (reduce_unit r hr))
  rw [Rat.cast_sum] at hc
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_sub,Rat.cast_ofNat] at hc
  rw [U_exact d r 9 x (by linarith)]
  refine le_trans (sum_le_sum ?_) (hc.trans (sub_le_sub rho_low ?_))
  swap
  · exact div_le_div_of_nonneg_left (by norm_num [B] : 0 ≤ B) (tv_pos _) hi.2.1.le
  intro k hk
  have hk' := mem_range.mp hk
  have he := (Rat.cast_le (K := ℝ)).mpr (hd.powers k hk')
  push_cast at he
  exact mul_le_mul ((pow_le_pow_left₀ slope_bias.compl.1.le gamma_le k).trans he)
    (gate_band hi (by omega) r d) (gate_bounds hd _ _).1 (by positivity)

lemma high_gate (r : ℕ) (d : Data) (hx : 128 < x) : gate d r x ≤ 1-A/x := by
  rw [gate,base,ite_eq_right hx.not_ge]
  split
  · exact le_rfl
  · rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < x),A]
    linarith

lemma balance : 1+(1-Rates.slope)*rho = rho := by
  rw [sub_mul,one_mul,rho,mul_inv_cancel₀ slope_bias.1.ne']
  ring

lemma high_bound (hd : Valid d) (hr : r%3 ≠ 0) (hl : 64 < x) :
    U d r x ≤ rho-B/x := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x (by norm_num : 1 < (2:ℝ))
  induction n generalizing r x with
  | zero => rw [pow_zero] at hn; linarith
  | succ n ih =>
    rcases le_or_gt x 128 with hu|hu
    · exact band_bound hd hr hl hu
    rw [U_rec hd]
    have ht := ih (half_unit hr) (show 64 < x/2 by linarith)
      (by rw [pow_succ] at hn; linarith)
    apply (add_le_add (high_gate r d hu) (mul_le_mul_of_nonneg_left ht slope_bias.compl.1.le)).trans
    calc
      _ = 1+(1-Rates.slope)*rho-(A+2*(1-Rates.slope)*B)/x := by ring
      _ ≤ _ := by
        rw [balance]
        exact sub_le_sub_left (div_le_div_of_nonneg_right capacity (by linarith)) _

lemma high_cost (hd : Valid d) (r : ℕ) (hu : 128 < x) :
    Rates.slope * bump x ^ p * U d (child r true) ((3*x+1)/2) + 1/(500*x) ≤
      base d r x := by
  have hx : 0 < x := by linarith
  have hy : 64 < (3*x+1)/2 := by linarith
  have ht := high_bound hd (r := child r true) (target_unit r 0) hy
  have hs := slope_bias.1
  have hb := rpow_one_add_le_one_add_mul_self (s := 1/(3*x)) (by
    exact le_trans (by norm_num) (by positivity : (0:ℝ) ≤ 1/(3*x))) p_bias.1.le p_bias.2.le
  have he : Rates.slope * U d (child r true) ((3*x+1)/2) ≤
      1-(A+p/3+1/500)/x := by
    have hf : 128/385 ≤ x/(3*x+1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hj := room.trans (mul_le_mul_of_nonneg_left hf
      (by unfold B; positivity : 0 ≤ 2*B*Rates.slope))
    apply (mul_le_mul_of_nonneg_left ht hs.le).trans
    rw [mul_sub,rho,mul_inv_cancel₀ hs.ne']
    apply sub_le_sub_left
    rw [div_le_iff₀ hx]
    convert hj using 1
    field_simp
  have hv : 0 ≤ Rates.slope * U d (child r true) ((3*x+1)/2) :=
    mul_nonneg hs.le (U_bounds hd _ _).1
  rw [base,ite_eq_right hu.not_ge,mul_right_comm Rates.slope]
  have hp := p_bias.1
  have h₁ := mul_le_mul_of_nonneg_left (he.trans (sub_le_self _ (by unfold A; positivity)))
    (by positivity : 0 ≤ p*(1/(3*x)))
  have h₂ := mul_le_mul_of_nonneg_left hb hv
  rw [mul_add,mul_one] at h₂
  unfold bump
  calc
    _ ≤ 1-(A+p/3+1/500)/x+1*(p*(1/(3*x)))+1/(500*x) := by linarith only [h₁,h₂,he]
    _ = _ := by ring

end Grid

end
end Collatz.Weights
