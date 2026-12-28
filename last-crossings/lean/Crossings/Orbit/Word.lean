module
public import Crossings.Orbit.Displacement

/-! Forward subwords: exact local values of the slope and one-sided bounds for the intercept. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

theorem R_word (h : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n) :
    seq U (fun n => Finite.px (step^[i n] (x n)) (j n-i n)) = (W.R i j).val := by
  rw [← W.R_val (h.mono (fun _ e => e.1.trans e.2)) (h.mono (fun _ e => e.2))]
  apply seq_eq.mpr
  filter_upwards [h] with n hn
  have a := Finite.px_add (x n) (i n) (j n-i n)
  rw [Nat.add_sub_of_le hn.1] at a
  rw [a,mul_div_cancel_left₀ _ (Finite.px_ne _ _)]

theorem D_word (h : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n) :
    seq U (fun n => Finite.ps (step^[i n] (x n)) (j n-i n)) = (W.D i j).val := by
  rw [W.D_eq]
  change _ = (W.R i j).val * (W.N j).val - (W.N i).val
  rw [← W.R_word h,← W.N_val (h.mono (fun _ e => e.2)),
    ← W.N_val (h.mono (fun _ e => e.1.trans e.2))]
  apply (seq_eq (g := fun n => Finite.px (step^[i n] (x n)) (j n-i n) *
    step^[j n] (x n) - step^[i n] (x n))).mpr
  filter_upwards [h] with n hn
  rw [Finite.ps,← iterate_add_apply,Nat.sub_add_cancel hn.1]

theorem R_two (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) :
    W.scale.w v2 (W.R i j) = (u-t) * log 2 := by
  rw [R,W.scale.w_div v2 (W.X_ne _) (W.X_ne _),W.X_two hi li,W.X_two hj lj,sub_mul]

theorem R_three (h : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n)
    (li : Lim U H i t) (lj : Lim U H j u) (m : 0 < low W.p t u) :
    W.scale.w v3 (W.R i j) = -((u-t)*log 2 + W.p u - W.p t) := by
  have self : lv v3 3 = -log 3 := by simpa [v3,three] using lv_p_self three
  have other : lv v3 2 = 0 := by simpa [v3,two,three] using lv_p_other three two primes_ne.symm
  have a : W.scale.Rate (fun n =>
      (ones (word (j n - i n) (step^[i n] (x n))):ℝ) * log 3)
      ((u-t)*log 2 + W.p u - W.p t) := W.ones_lim h li lj m
  apply neg_injective
  rw [neg_neg]
  apply (W.scale.w_spec' v3 (x := W.R i j) (W.R_word h)).unique
  apply a.congr
  filter_upwards with n
  rw [Finite.px,lv_div _ (by positivity) (by positivity),lv_pow,lv_pow,self,other,mul_zero,mul_neg]
  ring

theorem R_inf (h : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n)
    (li : Lim U H i t) (lj : Lim U H j u) (m : 0 < low W.p t u) :
    W.scale.w none (W.R i j) = W.p u - W.p t := by
  have f := (W.R_unit i j).balance
  have p : places corePrimes = {none,v2,v3} := by simp [places,corePrimes,v2,v3]
  rw [p,Finset.sum_insert (by simp [v2,v3]),
    Finset.sum_insert (by simp [v2,v3,primes_ne]),Finset.sum_singleton,
    W.R_three h li lj m,W.R_two (h.mono (fun _ e => e.1.trans e.2))
      (h.mono (fun _ e => e.2)) li lj] at f
  linarith

theorem X_other (i : ℕ → ℕ) (p : Pr) (e : p ≠ two) (g : p ≠ three) :
    W.scale.w (some p) (W.X i) = 0 :=
  (W.X_unit i).outside _ (by simp [corePrimes,e,g])

theorem D_finite (h : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n)
    (p : Pr) (e : p ≠ three) :
    0 ≤ W.scale.w (some p) (W.D i j) := by
  have other : lv (some p) 3 = 0 := by simpa [three] using lv_p_other p three e
  apply neg_nonpos.mp
  apply (W.scale.w_spec' (some p) (x := W.D i j) (W.D_word h)).le (W.scale.rate_const 0)
  filter_upwards with n
  rw [Finite.ps_word]
  by_cases z : (intercept (j n-i n) (word (j n-i n) (step^[i n] (x n))):ℚ) = 0
  · rw [z,zero_div,lv_zero]
  rw [lv_div _ z (by positivity),lv_pow,other,mul_zero,sub_zero]
  exact lv_nat _ _

theorem D_three (h : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n) :
    W.scale.w v3 (W.R i j) ≤ W.scale.w v3 (W.D i j) := by
  have other : lv v3 2 = 0 := by simpa [v3,two,three] using lv_p_other three two primes_ne.symm
  apply neg_le_neg_iff.mp
  apply (W.scale.w_spec' v3 (x := W.D i j) (W.D_word h)).le
    (W.scale.w_spec' v3 (x := W.R i j) (W.R_word h))
  filter_upwards with n
  rw [Finite.px,lv_div _ (by positivity) (by positivity),lv_pow,other,mul_zero,Finite.ps_word]
  by_cases z : (intercept (j n-i n) (word (j n-i n) (step^[i n] (x n))):ℚ) = 0
  · rw [z,zero_div,lv_zero]
    have self : lv v3 3 = -log 3 := by simpa [v3,three] using lv_p_self three
    rw [lv_pow,self,zero_sub,mul_neg,neg_neg]
    exact mul_nonneg (Nat.cast_nonneg _) log_three_pos.le
  rw [lv_div _ z (by positivity)]
  exact sub_le_sub (lv_nat _ _) le_rfl

theorem D_inf (h : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n)
    (li : Lim U H i t) (lj : Lim U H j u) (m : 0 < low W.p t u) :
    low W.p t u - W.p t ≤ W.scale.w none (W.D i j) := by
  have l := W.scale.w_spec' none (x := W.D i j) (W.D_word h)
  have e : ∀ n, lv none (Finite.ps (step^[i n] (x n)) (j n-i n)) =
      log (realIntercept (x n) (i n) (j n)) := by
    intro n
    rw [lv,localAbs,Finite.ps_word]
    simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
    rw [abs_of_nonneg (by positivity)]
    rfl
  by_contra! ne
  have less : W.p t - low W.p t u < - W.scale.w none (W.D i j) := by linarith
  obtain ⟨a,ha,hb⟩ := exists_between less
  obtain ⟨n,h₁,h₂⟩ := ((W.intercept_bound h li lj m ha).and
    (l.tendsto.eventually (lt_mem_nhds hb))).exists
  rw [e] at h₂
  exact h₁.not_ge h₂.le

/-- For the inverse cost, all omitted finite places have the favourable
sign. The zero case uses the same convention as every other local value. -/
theorem D_lambda (h : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ J n)
    (li : Lim U H i t) (lj : Lim U H j u) (m : 0 < low W.p t u) :
    W.scale.e (W.D i j)⁻¹ ≤ (u-t)*log 2 + W.p u - low W.p t u := by
  let F : Finset Place := {none,v3}
  have le : ∑ v ∈ F, W.scale.w v (W.D i j) ≤ ∑' v, W.scale.w v (W.D i j) := by
    apply ge_of_tendsto (W.scale.summable (W.D i j)).hasSum
    filter_upwards [eventually_ge_atTop F] with G hG
    refine Finset.sum_le_sum_of_subset_of_nonneg hG ?_
    intro v _ nv
    cases v with
    | none => exact False.elim (nv (by simp [F]))
    | some p =>
      apply W.D_finite h p
      intro e
      subst p
      exact nv (by simp [F,v3])
  rw [show F = {none,v3} from rfl, Finset.sum_insert (by simp [v3]),Finset.sum_singleton] at le
  rw [W.scale.e_inv (W.D_int i j)]
  linarith [W.D_inf h li lj m,W.D_three h,W.R_three h li lj m]

theorem R_w (i j : ℕ → ℕ) (v : Place) :
    W.scale.w v (W.R i j) = W.scale.w v (W.X j) - W.scale.w v (W.X i) :=
  W.scale.w_div _ (W.X_ne j) (W.X_ne i)

end Crossings.Geometry.Window
