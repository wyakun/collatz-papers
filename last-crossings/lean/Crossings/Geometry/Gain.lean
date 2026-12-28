module
public import Crossings.Geometry.Cut

/-! Uniform gain error at positive minimum, and limiting even counts. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


/-- Logarithmic defect from the parity slope over [i,j). -/
def err (x i j : ℕ) : ℝ := ht x j - ht x i + ((j:ℝ)-i)*Real.log 2 -
  (ones (word (j-i) (step^[i] x)):ℝ)*Real.log 3

theorem err_step (y : ℕ) :
    let r := Real.log ((step y:ℝ)+1) - Real.log ((y:ℝ)+1) + Real.log 2 -
      ((y%2:ℕ):ℝ)*Real.log 3
    0 ≤ r ∧ r ≤ Real.exp (-Real.log ((y:ℝ)+1)) := by
  dsimp
  have hx : 0 < (y:ℝ)+1 := by positivity
  have hz : 0 < (step y:ℝ)+1 := by positivity
  rw [Real.exp_neg,Real.exp_log hx]
  rcases (show y%2 = 0 ∨ y%2 = 1 by omega) with h|h
  · have e : 2*((step y:ℝ)+1) = (y:ℝ)+2 := by
      exact_mod_cast (show 2 * (step y + 1) = y + 2 by rw [step,h]; simp; omega)
    have es := congrArg Real.log e
    rw [Real.log_mul (by norm_num) hz.ne'] at es
    have hl := Real.log_le_log hx (show (y:ℝ)+1 ≤ y+2 by linarith)
    have up := Real.log_le_sub_one_of_pos (show 0 < ((y:ℝ)+2) / (y+1) by positivity)
    rw [Real.log_div (by positivity) hx.ne'] at up
    have id : ((y:ℝ)+2)/(y+1)-1 = ((y:ℝ)+1)⁻¹ := by field_simp; ring
    rw [id] at up
    rw [h,Nat.cast_zero]
    constructor <;> linarith
  · have e : 2*((step y:ℝ)+1) = 3*((y:ℝ)+1) := by
      exact_mod_cast (show 2 * (step y + 1) = 3 * (y + 1) by rw [step,h]; simp; omega)
    have es := congrArg Real.log e
    rw [Real.log_mul (by norm_num) hz.ne', Real.log_mul (by norm_num) hx.ne'] at es
    rw [h,Nat.cast_one]
    constructor <;> linarith [inv_pos.mpr hx]

theorem err_bound (x : ℕ) {i j : ℕ} (h : i ≤ j) {m : ℝ}
    (hmin : ∀ k ∈ Icc i j, m ≤ ht x k) :
    0 ≤ err x i j ∧ err x i j ≤ ((j:ℝ)-i)*Real.exp (-m) := by
  induction j, h using Nat.le_induction with
  | base => simp [err,ones]
  | succ j hij ih =>
    have prev := ih (fun k hk => hmin k ⟨hk.1,hk.2.trans j.le_succ⟩)
    have bound := Real.exp_le_exp.mpr (neg_le_neg (hmin j ⟨hij,j.le_succ⟩))
    have hs := err_step (step^[j] x)
    dsimp at hs
    have sc : ones (word (j+1-i) (step^[i] x)) =
        ones (word (j-i) (step^[i] x)) + step^[j] x % 2 := by
      rw [show j+1-i = j-i+1 by omega,split_ones,← iterate_add_apply,Nat.sub_add_cancel hij]
      simp [ones_succ,show ones (word 0 (step (step^[j] x))) = 0 by simp [ones]]
    unfold err ht at prev ⊢
    unfold ht at bound
    rw [sc,iterate_succ_apply']
    push_cast
    constructor <;> linarith [prev.1,prev.2,hs.1,hs.2]

namespace Window
variable (W : Window U H J x)
include W

theorem err_lim {i j : ℕ → ℕ} {a b : ℝ}
    (hi : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n)
    (li : Lim U H i a) (lj : Lim U H j b) (h : 0 < low W.p a b) :
    Tendsto (fun n => err (x n) (i n) (j n) / H n) U (𝓝 0) := by
  have lm := W.tendsto_pos_top (W.low_lim hi li lj) h
  have l := (lj.sub li).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp lm)
  rw [mul_zero] at l
  apply Tendsto.squeeze' tendsto_const_nhds l
  · filter_upwards [hi,W.grow_pos] with n hn g
    exact div_nonneg (err_bound (x n) hn.1 (fun _ hk => ht_min_le _ hk)).1 g.le
  · filter_upwards [hi,W.grow_pos] with n hn g
    rw [← sub_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (err_bound (x n) hn.1 (fun _ hk => ht_min_le _ hk)).2 g.le

theorem ones_lim {i j : ℕ → ℕ} {a b : ℝ}
    (hi : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n)
    (li : Lim U H i a) (lj : Lim U H j b) (h : 0 < low W.p a b) :
    Tendsto (fun n => (ones (word (j n - i n) (step^[i n] (x n))):ℝ) * Real.log 3 / H n)
      U (𝓝 ((b-a)*Real.log 2 + W.p b - W.p a)) := by
  have l := ((((lj.sub li).mul_const (Real.log 2)).add
    (W.p_lim (hi.mono (fun _ hn => hn.2)) lj)).sub
    (W.p_lim (hi.mono (fun _ hn => hn.1.trans hn.2)) li)).sub (W.err_lim hi li lj h)
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards with n
  unfold err
  ring

theorem e_lim (c d : ℝ) : Tendsto (fun n =>
    ((even (x n) (W.I d n):ℝ) - even (x n) (W.I c n)) / H n) U (𝓝 (W.e c d)) := by
  apply ultra_sandwich W.duration.neg W.duration
  filter_upwards [W.grow_pos] with n g
  have hc : (even (x n) (W.I c n):ℝ) ≤ J n := by
    exact_mod_cast (even_le _ _).trans (W.I_le c n)
  have hd : (even (x n) (W.I d n):ℝ) ≤ J n := by
    exact_mod_cast (even_le _ _).trans (W.I_le d n)
  rw [← neg_div]
  constructor <;> apply div_le_div_of_nonneg_right _ g.le <;>
    linarith [Nat.cast_nonneg (α := ℝ) (even (x n) (W.I c n)),
      Nat.cast_nonneg (α := ℝ) (even (x n) (W.I d n))]

theorem e_add (a b c : ℝ) : W.e a c = W.e a b + W.e b c := by
  apply tendsto_nhds_unique (W.e_lim a c)
  apply ((W.e_lim a b).add (W.e_lim b c)).congr'
  filter_upwards with n
  ring

theorem e_self (a : ℝ) : W.e a a = 0 := by linarith [W.e_add a a a]

theorem e_nonneg {a b : ℝ} (h : a ≤ b) : 0 ≤ W.e a b := by
  apply ge_of_tendsto (W.e_lim a b)
  filter_upwards [W.grow_pos,W.I_mono h] with n g hn
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast even_mono (x n) hn)) g.le

theorem e_gap_lim {c d : ℝ} (h : c ≤ d) :
    Lim U H (fun n => even (step^[W.I c n] (x n)) (W.I d n - W.I c n)) (W.e c d) := by
  apply (W.e_lim c d).congr'
  filter_upwards [W.I_mono h] with n hn
  have e : even (x n) (W.I d n) =
      even (x n) (W.I c n) + even (step^[W.I c n] (x n)) (W.I d n - W.I c n) := by
    rw [← even_add,Nat.add_sub_of_le hn]
  rw [e,Nat.cast_add,add_sub_cancel_left]

theorem e_id {c d : ℝ} (hc : c ∈ W.band) (hd : d ∈ W.band) (h : c ≤ d) :
    (W.q d - W.q c - W.e c d)*Real.log 3 = (W.q d - W.q c)*Real.log 2 + d - c := by
  have hI := W.I_mono h
  have li := W.I_lim c
  have lj := W.I_lim d
  have m := W.low_q hc (W.q_mono h) (W.q_mem d).2
  have k := W.ones_lim (hI.mono (fun n hn => ⟨hn,W.I_le d n⟩)) li lj
    (m.symm ▸ W.band_pos hc)
  rw [W.p_q hc,W.p_q hd] at k
  apply tendsto_nhds_unique _ k
  apply (((lim_sub lj li hI).sub (W.e_gap_lim h)).mul_const (Real.log 3)).congr'
  filter_upwards with n
  unfold even
  rw [Nat.cast_sub (ones_le _ _),sub_div,sub_sub_cancel,div_mul_eq_mul_div]

theorem e_gain {c d : ℝ} (hc : c ∈ W.band) (hd : d ∈ W.band) (h : c ≤ d) :
    d-c = (gamma-1)*(W.q d-W.q c)*Real.log 2 - gamma*W.e c d*Real.log 2 := by
  have m := W.e_id hc hd h
  rw [← gamma_log_two] at m
  linarith

theorem e_speed {c d ξ : ℝ} (hc : c ∈ W.band) (hd : d ∈ W.band)
    (h : c ≤ d) (he : ξ * (W.q d-W.q c) ≤ W.e c d) :
    d-c ≤ (gamma*(1-ξ)-1)*(W.q d-W.q c)*Real.log 2 := by
  have m := W.e_id hc hd h
  have hmul := mul_le_mul_of_nonneg_right he log_three_pos.le
  rw [← gamma_log_two] at m hmul
  linarith

end Window
end Crossings.Geometry
