module
public import Crossings.Orbit.Word
public import Crossings.Geometry.Glue

/-! Weights of horizontal coordinates and differences of intercepts at last crossings. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

variable {c d : ℝ}

theorem cuts_adjacent (h : c ≤ d) :
    ∀ᶠ n in (U : Filter ℕ), W.I c n ≤ W.I d n ∧ W.I d n ≤ J n :=
  (W.I_mono h).and (W.at_I d)

theorem cuts_pos (hc : c ∈ W.band) (h : c ≤ d) : 0 < low W.p (W.q c) (W.q d) := by
  rw [W.low_q hc (W.q_mono h) (W.q_mem d).2]
  exact W.band_pos hc

theorem cuts_inf (hc : c ∈ W.band) (hd : d ∈ W.band) (h : c ≤ d) :
    W.scale.w none (W.R (W.I c) (W.I d)) = d-c := by
  rw [W.R_inf (W.cuts_adjacent h) (W.I_lim c) (W.I_lim d) (W.cuts_pos hc h),W.p_q hc,W.p_q hd]

theorem cuts_three (hc : c ∈ W.band) (hd : d ∈ W.band) (h : c ≤ d) :
    W.scale.w v3 (W.R (W.I c) (W.I d)) =
      -((W.q d-W.q c)*log 2 + d-c) := by
  rw [W.R_three (W.cuts_adjacent h) (W.I_lim c) (W.I_lim d) (W.cuts_pos hc h),W.p_q hc,W.p_q hd]

theorem X_mono (hc : c ∈ W.band) (hd : d ∈ W.band) (h : c ≤ d)
    (v : Place) (ne : v ≠ v3) :
    W.scale.w v (W.X (W.I c)) ≤ W.scale.w v (W.X (W.I d)) := by
  rw [← sub_nonneg,← W.R_w]
  cases v with
  | none => rw [W.cuts_inf hc hd h]; exact sub_nonneg.mpr h
  | some p =>
    by_cases m : p = two
    · subst p
      rw [W.R_two (W.at_I c) (W.at_I d) (W.I_lim c) (W.I_lim d)]
      exact mul_nonneg (sub_nonneg.mpr (W.q_mono h)) log_two_pos.le
    · exact ((W.R_unit (W.I c) (W.I d)).outside _ (by
        simp [corePrimes,m,show p ≠ three from fun e => ne (congrArg some e)])).ge

theorem X_three_mono (hc : c ∈ W.band) (hd : d ∈ W.band) (h : c ≤ d) :
    W.scale.w v3 (W.X (W.I d)) ≤ W.scale.w v3 (W.X (W.I c)) := by
  rw [← sub_nonpos,← W.R_w,W.cuts_three hc hd h]
  linarith [mul_nonneg (sub_nonneg.mpr (W.q_mono h)) log_two_pos.le]

theorem X_two_strict (hc : c ∈ W.band) (hd : d ∈ W.band) (h : c < d) :
    W.scale.w v2 (W.X (W.I c)) < W.scale.w v2 (W.X (W.I d)) := by
  rw [W.X_two (W.at_I c) (W.I_lim c),W.X_two (W.at_I d) (W.I_lim d)]
  exact mul_lt_mul_of_pos_right (W.q_strict hc hd h) log_two_pos

theorem cut_nonneg (hc : c ∈ W.band) (h : c ≤ d) (v : Place) (ne : v ≠ v3) :
    0 ≤ W.scale.w v (W.D (W.I c) (W.I d)) := by
  cases v with
  | none =>
    have m := W.D_inf (W.cuts_adjacent h) (W.I_lim c) (W.I_lim d) (W.cuts_pos hc h)
    rw [W.low_q hc (W.q_mono h) (W.q_mem d).2,W.p_q hc,sub_self] at m
    exact m
  | some p => exact W.D_finite (W.cuts_adjacent h) p (fun e => ne (congrArg some e))

theorem difference_nonzero (hn : W.S j - W.S i ≠ 0) : W.D i j ≠ 0 :=
  div_ne_zero hn (W.X_ne _)

theorem diff_left (hc : c ∈ W.band) (h : c ≤ d)
    (hn : W.S (W.I d) - W.S (W.I c) ≠ 0) (v : Place) (ne : v ≠ v3) :
    W.scale.w v (W.X (W.I c)) ≤ W.scale.w v (W.S (W.I d) - W.S (W.I c)) := by
  rw [← W.D_mul,W.scale.w_mul _ (W.X_ne _) (W.difference_nonzero hn)]
  exact le_add_of_nonneg_right (W.cut_nonneg hc h v ne)

theorem diff_right (h : c ≤ d) (hn : W.S (W.I d) - W.S (W.I c) ≠ 0) :
    W.scale.w v3 (W.X (W.I d)) ≤ W.scale.w v3 (W.S (W.I d) - W.S (W.I c)) := by
  rw [← W.D_mul,W.scale.w_mul _ (W.X_ne _) (W.difference_nonzero hn)]
  have g := W.D_three (W.cuts_adjacent h)
  rw [W.R_w] at g
  linarith

theorem small_integral {a : W.scale.L} (h : a ∈ W.scale.K) : a ∈ W.scale.O :=
  W.scale.O.algebraMap_mem ⟨a,h⟩

theorem weighted_small (i : ℕ → ℕ) (a : W.scale.K) (v : Place) (hn : W.X i * a.val ≠ 0) :
    W.scale.w v (W.X i * a.val) = W.scale.w v (W.X i) := by
  rw [W.scale.w_mul _ (W.X_ne i) (right_ne_zero_of_mul hn),W.scale.w_small _ a.property,add_zero]

theorem w_sum_bound (v : Place) (r : ℝ) {y z : W.scale.L}
    (hy : y ≠ 0 → r ≤ W.scale.w v y) (hz : z ≠ 0 → r ≤ W.scale.w v z)
    (nz : y+z ≠ 0) : r ≤ W.scale.w v (y+z) := by
  by_cases a : y = 0
  · rw [a,zero_add] at nz ⊢
    exact hz nz
  by_cases b : z = 0
  · rw [b,add_zero] at nz ⊢
    exact hy nz
  exact (le_min (hy a) (hz b)).trans (W.scale.w_add _ a b nz)

end Crossings.Geometry.Window
