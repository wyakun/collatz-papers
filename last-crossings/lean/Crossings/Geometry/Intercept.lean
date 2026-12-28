module
public import Crossings.Geometry.Gain

/-! Real-place estimate for the relative affine intercept on a positive subwindow. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


def realIntercept (x i j : ℕ) : ℝ :=
  let m := j-i
  let w := word m (step^[i] x)
  (intercept m w:ℝ) / 3^(ones w)

theorem realIntercept_nonneg (x i j : ℕ) : 0 ≤ realIntercept x i j := by
  unfold realIntercept
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem err_exp (x : ℕ) {i j : ℕ} (h : i ≤ j) :
    Real.exp (err x i j) * ((step^[i] x:ℝ)+1) =
    (2:ℝ)^(j-i)*((step^[j] x:ℝ)+1) / 3^(ones (word (j-i) (step^[i] x))) := by
  unfold err ht
  rw [← Nat.cast_sub h, ← Real.log_pow, ← Real.log_pow, Real.exp_sub, Real.exp_add,
    Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity),
    Real.exp_log (by positivity), Real.exp_log (by positivity)]
  field_simp

theorem intercept_le_err (x : ℕ) {i j : ℕ} (h : i ≤ j) :
    realIntercept x i j ≤ 1 + ((step^[i] x:ℝ)+1)*Real.exp (err x i j)*err x i j := by
  let u := ones (word (j-i) (step^[i] x))
  let z : ℝ := (step^[i] x:ℝ)+1
  let v := err x i j
  have aff : (2:ℝ)^(j-i)*(step^[j] x:ℝ) =
      3^u * (step^[i] x:ℝ) + (intercept (j-i) (word (j-i) (step^[i] x)):ℝ) := by
    have a := affine_word (j-i) (step^[i] x)
    rw [← iterate_add_apply,Nat.sub_add_cancel h] at a
    exact_mod_cast a
  have lower : realIntercept x i j + (step^[i] x:ℝ) ≤ Real.exp v * z := by
    rw [show Real.exp v*z = _ from err_exp x h,mul_add,aff]
    unfold realIntercept
    dsimp
    field_simp
    linarith [show (0:ℝ) < 2^(j-i) by positivity]
  have zp : 0 < z := by unfold z; positivity
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v))
    (mul_pos zp (Real.exp_pos v)).le
  rw [mul_assoc z _ (Real.exp (-v)),← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hm
  change _ ≤ 1 + z * Real.exp v * v
  linarith [show z = (step^[i] x:ℝ)+1 by rfl]

theorem log_intercept_bound (x : ℕ) {i j : ℕ} (h : i ≤ j) {m : ℝ}
    (hm : ∀ k ∈ Icc i j, m ≤ ht x k) :
    Real.log (1 + realIntercept x i j) ≤
      Real.log ((j:ℝ)-i+2) + ht x i - m + err x i j := by
  let z := (step^[i] x:ℝ)+1
  let n := (j:ℝ)-i
  let v := err x i j
  have hn : 0 ≤ n := sub_nonneg.mpr (by exact_mod_cast h)
  have hz : 0 < z := by unfold z; positivity
  have pos : 0 < Real.exp v := Real.exp_pos _
  have l := (err_bound x h hm).1
  have u := (err_bound x h hm).2
  have e : 1 ≤ z * Real.exp (-m) * Real.exp v := by
    have hl := Real.one_le_exp_iff.mpr (sub_nonneg.mpr (hm i ⟨le_rfl,h⟩))
    unfold ht at hl
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hz] at hl
    exact one_le_mul_of_one_le_of_one_le hl (Real.one_le_exp_iff.mpr l)
  have d : 1 + realIntercept x i j ≤ (n+2)*z*Real.exp (-m)*Real.exp v := by
    have e₁ : realIntercept x i j ≤ 1+z*Real.exp v*v := intercept_le_err x h
    have e₂ : z*Real.exp v*v ≤ z*Real.exp v*(n*Real.exp (-m)) :=
      mul_le_mul_of_nonneg_left u (mul_pos hz pos).le
    linarith
  have p := Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (realIntercept_nonneg _ _ _)) d
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hz.ne',Real.log_exp,Real.log_exp] at p
  exact p.trans_eq (by unfold ht; dsimp [z,n,v]; ring)

namespace Window
variable (W : Window U H J x)
include W

theorem log_size :
    Tendsto (fun n => Real.log ((J n:ℝ) + 2 + H n) / H n) U (𝓝 0) := by
  let f (n : ℕ) := (J n:ℝ)+2+H n
  have h : Tendsto f U atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by positivity)) W.grow
  have k : Tendsto (fun n => f n / H n) U (𝓝 (W.T+1)) := by
    have lv := (W.duration.add (W.lim_const 2)).add (W.scale_lim 1)
    simpa only [Nat.cast_ofNat,one_mul,add_zero,add_div,f] using lv
  have m := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h).mul k
  rw [zero_mul] at m
  apply m.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  change Real.log (f n) / f n * (f n / H n) = Real.log (f n) / H n
  rw [← mul_div_assoc,div_mul_cancel₀ _ hn.ne']

theorem intercept_tiny {i j : ℕ → ℕ} {a b : ℝ}
    (hi : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n)
    (li : Lim U H i a) (lj : Lim U H j b) (h : 0 < low W.p a b)
    {t : ℝ} (ht : W.p a - low W.p a b < t) :
    ∀ᶠ n in (U : Filter ℕ), Real.log (1 + realIntercept (x n) (i n) (j n)) / H n < t := by
  have lv := (((W.log_size.add (W.p_lim (hi.mono (fun _ hn => hn.1.trans hn.2)) li)).sub
    (W.low_lim hi li lj)).add (W.err_lim hi li lj h))
  rw [zero_add,add_zero] at lv
  filter_upwards [hi,W.grow_pos,lv.eventually (gt_mem_nhds ht)] with n hn g m
  refine lt_of_le_of_lt ?_ m
  simp only [← add_div,← sub_div]
  apply div_le_div_of_nonneg_right _ g.le
  apply (log_intercept_bound (x n) hn.1 (fun _ hk => ht_min_le _ hk)).trans
  have h₁ : (i n:ℝ) ≤ j n := by exact_mod_cast hn.1
  have h₂ : (j n:ℝ) ≤ J n := by exact_mod_cast hn.2
  have hb := Real.log_le_log (x := (j n:ℝ) - i n + 2) (y := (J n:ℝ)+2+H n)
    (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (i n)])
  linarith

theorem intercept_bound {i j : ℕ → ℕ} {a b : ℝ}
    (hi : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n)
    (li : Lim U H i a) (lj : Lim U H j b) (h : 0 < low W.p a b)
    {t : ℝ} (ht : W.p a - low W.p a b < t) :
    ∀ᶠ n in (U : Filter ℕ), Real.log (realIntercept (x n) (i n) (j n)) / H n < t := by
  filter_upwards [W.grow_pos,W.intercept_tiny hi li lj h ht] with n g m
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ g.le) m
  rcases (realIntercept_nonneg (x n) (i n) (j n)).eq_or_lt with eq|lt
  · rw [← eq]
    simp
  · exact Real.log_le_log lt (le_add_of_nonneg_left one_pos.le)

end Window
end Crossings.Geometry
