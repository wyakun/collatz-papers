module
public import Crossings.Sharp.WordSuffix
public import Crossings.Finite.Examples
public import Crossings.Finite.Testing

/-! Scale, endpoints and positive width of the explicit family.
The logarithms below use the actual states plus one. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Filter Geometry
open scoped Topology

variable {p n : ℕ}

theorem width_pos : 0 < width := by
  unfold width
  linarith [Finite.gamma_double]

theorem left_lt_right (p : ℕ) : left p < right p :=
  lt_add_of_pos_right _ (mul_pos width_pos log_two_pos)

theorem spanN_tendsto : Tendsto spanN atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun n => by simp only [id,spanN,half]; omega) tendsto_id

theorem size_tendsto : Tendsto (Finite.size spanN) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp spanN_tendsto

theorem band_eventually (hp : 5 ≤ p) :
    ∀ᶠ n in atTop, Finite.Band (start p n) (spanN n) (lo p n) (hi p n) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact valid_band hp hn

/-- Replacing an exponential main term by a quantity within a fixed
factor leaves its normalized logarithmic limit unchanged. -/
private theorem log_limit {u v : ℕ → ℕ} {L : ℝ}
    (scale : ∀ n, Real.log (v n) = L * Finite.size spanN n)
    (bounds : ∀ n, 0 < n → u n + 1 ≤ v n ∧ v n ≤ 11*(u n + 1)) :
    Tendsto (fun n => Real.log ((u n:ℝ) + 1) / Finite.size spanN n) atTop (𝓝 L) := by
  have low : Tendsto (fun n => L - Real.log 11 / Finite.size spanN n) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x:=L)).sub (size_tendsto.const_div_atTop (Real.log 11))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0,size_tendsto.eventually (eventually_gt_atTop 0)]
      with n hn s
    obtain ⟨l,h⟩ := bounds n hn
    have p : 0 < v n := by omega
    have e : Real.log (v n) ≤ Real.log (11*((u n:ℝ)+1)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h)
    rw [scale,Real.log_mul (by norm_num) (by positivity)] at e
    rw [le_div_iff₀ s,sub_mul,div_mul_cancel₀ _ s.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0,size_tendsto.eventually (eventually_gt_atTop 0)]
      with n hn s
    rw [div_le_iff₀ s,← scale]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (bounds n hn).1)

private theorem start_bounds (hp : 5 ≤ p) (hn : 0 < n) :
    start p n + 1 ≤ 2^(half n)*(2*p)^(half n) ∧
    2^(half n)*(2*p)^(half n) ≤ 11*(start p n + 1) := by
  have h := base_gt hp hn
  have le : 2^(half n) ≤ start p n := by
    unfold start
    exact Nat.le_mul_of_pos_right _ (by omega)
  have eq : start p n + 2^(half n)*10 = 2^(half n)*(2*p)^(half n) := by
    rw [start,← mul_add,Nat.sub_add_cancel h.le]
  have pos : 0 < 2^(half n) := by positivity
  omega

private theorem start_scale (hp : 5 ≤ p) (n : ℕ) :
    Real.log ((2^(half n)*(2*p)^(half n) : ℕ):ℝ) =
      (left p + Real.log 2 / 2) * Finite.size spanN n := by
  have pp : 0 < p := by omega
  unfold left Finite.size spanN
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  ring

/-- An explicit bound H₀ = O(N) in bits. -/
theorem start_bound (hp : 5 ≤ p) (hn : 0 < n) :
    bits (start p n) ≤ ((left p + Real.log 2 / 2) / Real.log 2) * Finite.size spanN n := by
  unfold bits
  rw [div_mul_eq_mul_div,← start_scale hp n]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (by exact_mod_cast (start_bounds hp hn).1)) log_two_pos.le

theorem initial_tendsto (hp : 5 ≤ p) :
    Tendsto (fun n => Geometry.ht (start p n) 0 / Finite.size spanN n) atTop
      (𝓝 (left p + Real.log 2 / 2)) :=
  log_limit (u:=start p) (start_scale hp) (fun _ hn => start_bounds hp hn)

theorem lo_tendsto (hp : 5 ≤ p) :
    Tendsto (fun n => lo p n * Real.log 2 / Finite.size spanN n) atTop (𝓝 (left p)) := by
  simp only [lo,bits,div_mul_cancel₀ _ log_two_pos.ne']
  refine log_limit (v:=fun n => (2*p)^(half n)) ?_ ?_
  · intro n
    unfold left Finite.size spanN
    push_cast
    rw [Real.log_pow]
    ring
  · intro n hn
    have := midpoint hp hn
    omega

theorem hi_tendsto (hp : 5 ≤ p) :
    Tendsto (fun n => hi p n * Real.log 2 / Finite.size spanN n) atTop (𝓝 (right p)) := by
  simp only [hi,bits,div_mul_cancel₀ _ log_two_pos.ne']
  refine log_limit (v:=fun n => 3^(2*n)*p^(half n)) ?_ ?_
  · intro n
    have pp : 0 < p := by omega
    unfold right left width Finite.size spanN half
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_mul (by positivity) (by positivity),← gamma_log_two]
    push_cast
    ring
  · intro n hn
    have := endpoint hp hn
    omega

end Crossings.Sharp
