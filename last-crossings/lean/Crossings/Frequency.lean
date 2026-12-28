module
public import Crossings.Profiles
public import Mathlib.Topology.Order.LiminfLimsup

/-! The fixed-start criterion at the end of §5.2.
The integer must be strictly between the minimum and the final bit height. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Frequency
open Real Filter Function Finset
open scoped Topology
open Classical

def HasLevel (x N : ℕ) : Prop :=
  ∃ m : ℤ, (∃ i ≤ N, bits (step^[i] x) < m) ∧ (m:ℝ) < bits (step^[N] x)

def hit (x i : ℕ) : ℝ := if HasLevel x (i+1) then 1 else 0
def average (x N : ℕ) : ℝ := (∑ i ∈ range N, hit x i) / N
def lag (x : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => ((step^[i] x)%2 : ℕ)

theorem positive {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < step^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [iterate_succ_apply',step]
    split <;> omega

theorem bit_lower {x : ℕ} (hx : 0 < x) : 1 ≤ bits x := by
  have a : (2:ℝ) ≤ (x:ℝ)+1 := by exact_mod_cast (show 2 ≤ x+1 by omega)
  rw [bits, le_div_iff₀ (log_pos (by norm_num)),one_mul]
  exact log_le_log (by norm_num) a

theorem odd_gain {x : ℕ} (hx : x%2 = 1) : bits (step x) = bits x + gamma - 1 := by
  have h : (2:ℝ)*((step x:ℝ)+1) = 3*((x:ℝ)+1) := by
    exact_mod_cast (show 2*(step x+1) = 3*(x+1) by
      rw [step, hx]; simp; omega)
  have a := congrArg log h
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity)] at a
  have l : 0 < log 2 := log_pos (by norm_num)
  unfold bits gamma
  field_simp
  linarith

theorem adjacent {x : ℕ} (i : ℕ)
    (h : (step^[i] x)%2 = 1) (g : (step^[i+1] x)%2 = 1) : HasLevel x (i+2) := by
  have u := odd_gain h
  have v := odd_gain g
  rw [← iterate_succ_apply' step] at u v
  have b : 3 < 2*gamma := by
    have e : log ((2:ℝ)^3) < log ((3:ℝ)^2) := log_lt_log (by norm_num) (by norm_num)
    rw [log_pow,log_pow] at e
    norm_num at e
    have l : 0 < log 2 := log_pos (by norm_num)
    unfold gamma
    field_simp
    linarith
  refine ⟨⌊bits (step^[i] x)⌋+1, ⟨i, by omega, ?_⟩, ?_⟩
  · push_cast
    exact Int.lt_floor_add_one _
  · push_cast
    linarith [Int.floor_le (bits (step^[i] x))]

theorem two_letters (x i : ℕ) :
    lag x i + lag x (i+1) ≤ 1 + hit x i := by
  have nz : 0 ≤ hit x i := by unfold hit; split <;> norm_num
  cases i with
  | zero =>
    have h : ((x%2 : ℕ):ℝ) ≤ 1 := by exact_mod_cast (show x%2 ≤ 1 by omega)
    simp only [lag,iterate_zero_apply]
    linarith
  | succ i =>
    rw [lag,lag]
    by_cases e : (step^[i] x)%2 = 1 ∧ (step^[i+1] x)%2 = 1
    · rw [hit,ite_eq_left (adjacent i e.1 e.2),e.1,e.2]
      norm_num
    · have a : (step^[i] x)%2 + (step^[i+1] x)%2 ≤ 1 := by omega
      exact le_trans (by exact_mod_cast a : _ ≤ (1:ℝ)) (by linarith)

theorem log_step {y : ℕ} (hy : 0 < y) (ne : y ≠ 1) :
    log (step y) - log y + log 2 ≤ ((y%2 : ℕ) : ℝ) * log (10/3) := by
  have s : 0 < step y := by rw [step]; split <;> omega
  have l : 0 < (y : ℝ) := by positivity
  have r : 0 < (step y : ℝ) := by positivity
  rcases (show y%2 = 0 ∨ y%2 = 1 by omega) with h|h
  · have e : (2:ℝ)*step y = y := by
      exact_mod_cast (show 2*step y = y by rw [step,h]; simp; omega)
    have t := congrArg log e
    rw [log_mul (by norm_num) (by positivity)] at t
    rw [h,Nat.cast_zero,zero_mul]
    linarith
  · have e : (2:ℝ)*step y ≤ 10/3*y := by
      have a : (3:ℝ)*(2*step y) ≤ 10*y := by
        exact_mod_cast (show 3*(2*step y) ≤ 10*y by rw [step,h]; simp; omega)
      linarith
    have t := log_le_log (by positivity) e
    rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity)] at t
    rw [h,Nat.cast_one,one_mul]
    linarith

theorem accumulated {x : ℕ} (hx : 0 < x) (away : ∀ i, step^[i] x ≠ 1) (N : ℕ) :
    (2 * log 2 - log (10/3)) * N - (2 * log x + log (10/3)) ≤
      log (10/3) * ∑ i ∈ range N, hit x i := by
  let a := log (10/3)
  have ap : 0 < a := log_pos (by norm_num)
  let potential := fun i => 2 * log (step^[i] x) - a * lag x i
  have one (i : ℕ) : potential (i+1) - potential i + (2*log 2 - a) ≤ a * hit x i := by
    have h := log_step (positive hx i) (away i)
    rw [← iterate_succ_apply' step] at h
    change _ ≤ lag x (i+1) * a at h
    unfold potential
    linarith [mul_le_mul_of_nonneg_left (two_letters x i) ap.le]
  have z := sum_le_sum (s := range N) (fun i _ => one i)
  rw [sum_add_distrib, sum_range_sub, sum_const,card_range,nsmul_eq_mul,← mul_sum] at z
  have last : lag x N ≤ 1 := by
    cases N with
    | zero => simp [lag]
    | succ i =>
      rw [lag]
      exact_mod_cast (show (step^[i] x)%2 ≤ 1 by omega)
  have p : -a ≤ potential N := by
    unfold potential
    have b := log_nonneg (show 1 ≤ (step^[N] x:ℝ) by exact_mod_cast positive hx N)
    linarith [mul_le_mul_of_nonneg_left last ap.le]
  have e : potential 0 = 2*log x := by simp [potential, lag]
  rw [e] at z
  change (2 * log 2 - a) * N - (2 * log x + a) ≤ a * _
  linarith

theorem bounded (x N : ℕ) : 0 ≤ average x N ∧ average x N ≤ 1 := by
  have hp (i) : 0 ≤ hit x i ∧ hit x i ≤ 1 := by unfold hit; split <;> norm_num
  have e : ∑ i ∈ range N, hit x i ≤ (N:ℝ) := by
    simpa using sum_le_sum (s := range N) (fun i _ => (hp i).2)
  unfold average
  refine ⟨div_nonneg (sum_nonneg fun i _ => (hp i).1) (by positivity), ?_⟩
  by_cases h : N = 0
  · simp [h]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr (by simpa using e)

theorem lower {x : ℕ} (hx : 0 < x) (away : ∀ i, step^[i] x ≠ 1) :
    2 * log 2 / log (10/3) - 1 ≤ liminf (average x) atTop := by
  let a := log (10/3)
  have ap : 0 < a := log_pos (by norm_num)
  let b := 2 * log 2 / a - 1
  let C := (2 * log x + a) / a
  have t : Tendsto (fun N : ℕ => b - C / (N:ℝ)) atTop (𝓝 b) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C
    simpa using (tendsto_const_nhds (x := b)).sub h
  change b ≤ _
  refine t.liminf_eq.ge.trans (liminf_le_liminf ?_ t.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_le atTop fun N => (bounded x N).2))
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (0:ℝ) < N := by positivity
  have h := accumulated hx away N
  unfold b C average
  dsimp only [a] at *
  field_simp
  linarith

theorem after_one {x : ℕ} (hx : 0 < x) {j : ℕ} (hj : step^[j] x = 1) :
    Tendsto (average x) atTop (𝓝 0) := by
  have small (n : ℕ) (hn : j ≤ n) : step^[n] x ≤ 2 := by
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n _ ih =>
      rw [iterate_succ_apply',step]
      split <;> omega
  have off (i : ℕ) (hi : j ≤ i) : hit x i = 0 := by
    rw [hit,ite_eq_right]
    rintro ⟨m,⟨k,_,hk⟩,hm⟩
    have lo : (1:ℝ) < m := (bit_lower (positive hx k)).trans_lt hk
    have u : bits (step^[i+1] x) ≤ gamma := by
      apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
      apply log_le_log (by positivity)
      exact_mod_cast (show step^[i+1] x + 1 ≤ 3 by have := small (i+1) (by omega); omega)
    have hi' := hm.trans_le u |>.trans gamma_range.2
    have a : (1:ℤ) < m := by exact_mod_cast lo
    have b : m < (2:ℤ) := by exact_mod_cast hi'
    omega
  refine (tendsto_natCast_atTop_atTop (R := ℝ) |>.const_div_atTop
    (∑ i ∈ range j, hit x i)).congr' ?_
  filter_upwards [eventually_ge_atTop j] with N hn
  unfold average
  rw [← sum_range_add_sum_Ico _ hn, sum_eq_zero (s := Ico j N)
    (fun i hi => off i (mem_Ico.mp hi).1),add_zero]

/-- The equivalence at the end of §5.2, for an arbitrary fixed
positive start. Neither branch assumes distinctness or convergence. -/
theorem criterion {x : ℕ} (hx : 0 < x) :
    (∃ i, step^[i] x = 1) ↔ liminf (average x) atTop ≤ 1 / 7 := by
  constructor
  · rintro ⟨i,h⟩
    rw [(after_one hx h).liminf_eq]
    norm_num
  · intro h
    by_contra! away
    have a := (lower hx away).trans h
    have g : log ((10/3:ℝ)^4) < log ((2:ℝ)^7) := log_lt_log (by norm_num) (by norm_num)
    rw [log_pow,log_pow] at g
    norm_num at g
    have l : 0 < log (10/3) := log_pos (by norm_num)
    rw [sub_le_iff_le_add, div_le_iff₀ l] at a
    linarith

end Frequency
end Crossings
