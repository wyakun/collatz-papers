module

public import Energy.Entropy.Numeric
public import Energy.Front.Barrier

@[expose] public section

/-! The critical entropy equation centers the recursion for truncated fractional moments. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

open Entropy

-- Here t is the parameter of the geometric law. The critical
-- fractional exponent is denoted by s_* in the paper.
def speed (t : ℝ) := -log (1-t)
def exponent (t : ℝ) := speed t / log 4
def correction (t : ℝ) := 3 / (2*exponent t)
def scaleAt (t : ℝ) (n : ℕ) :=
  exp (divergence t * n + correction t * log (n+1))

variable {t : ℝ}

lemma speed_pos (h : Critical t) : 0 < speed t :=
  neg_pos.mpr (log_neg (by linarith [h.1.2]) (by linarith [h.1.1]))

lemma speed_lt (h : Critical t) : speed t < log 4 := by
  have h' := log_lt_log (by norm_num : (0:ℝ) < 1/4) (show 1/4 < 1-t by linarith [h.1.2])
  rw [one_div,log_inv] at h'
  exact neg_lt.mp h'

lemma speed_gt (h : Critical t) : 2/3 * log 4 < speed t := by
  have hu : 1-t < 391/1000 := by linarith [(critical_bracket h).1]
  have hv : 0 < 1-t := by linarith [h.1.2]
  have hl := log_lt_log (pow_pos hv 3)
    ((pow_lt_pow_left₀ hu hv.le (by decide : (3:ℕ) ≠ 0)).trans
      (show (391/1000:ℝ)^3 < (4^2)⁻¹ by norm_num))
  rw [log_pow,log_inv,log_pow] at hl
  push_cast at hl
  rw [speed]
  linarith only [hl]

lemma exponent_range (h : Critical t) : exponent t ∈ Set.Ioo (2/3:ℝ) 1 := by
  have hl : 0 < log 4 := log_pos (by norm_num)
  rw [exponent]
  exact ⟨(lt_div_iff₀ hl).mpr (speed_gt h), (div_lt_one hl).mpr (speed_lt h)⟩

lemma correction_pos (h : Critical t) : 0 < correction t := by
  have : 0 < exponent t := lt_trans (by norm_num) (exponent_range h).1
  unfold correction
  positivity

lemma scaleAt_pos (t : ℝ) (n : ℕ) : 0 < scaleAt t n := exp_pos _

lemma correction_eq (h : Critical t) :
    correction t = 3/(2*speed t)*log 4 := by
  have hw := speed_pos h
  have h4 : 0 < log 4 := log_pos (by norm_num)
  unfold correction exponent
  field_simp

lemma wait_exp (h : Critical t) : exp (-speed t) = 1-t := by
  rw [speed,neg_neg,exp_log (by linarith [h.1.2])]

lemma jump_exp (h : Critical t) : exp (speed t*((1-t)/t)) = 3*t := by
  have ht := (critical_range h).1
  have hh := h.2
  unfold gapEntropy at hh
  rw [speed,show -log (1-t)*((1-t)/t) = log 3 + log t by linarith,
    exp_add,exp_log (by norm_num),exp_log ht]

lemma jump_log (h : Critical t) :
    divergence t + log (9/4) = (1-t)/t * log 4 := by
  have ht := (critical_range h).1
  rw [critical_value h,log_div (by norm_num) (by norm_num),
    show (9:ℝ) = 3^2 by norm_num,log_pow]
  push_cast
  field_simp
  ring

end
end Energy.Front

/-! Pointwise truncation of a tilted density at one, before averaging. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

def capRow (H : ℝ) (n : ℕ) (v : ℕ) := min 1 (H*tilt n v)
def trial (H : ℝ) (n : ℕ) := rowMean n (capRow H n)

lemma cap_level (H : ℝ) (n : ℕ) : Level n (capRow H n) :=
  fun v => by rw [capRow,capRow,tilt_level n v]

lemma trial_nn {H : ℝ} (h : 0 ≤ H) (n : ℕ) : 0 ≤ trial H n :=
  mean_nonneg _ fun _ => le_min zero_le_one (mul_nonneg h (tilt_nonneg _ _))

lemma trial_one (H : ℝ) (n : ℕ) : trial H n ≤ 1 :=
  (mean_le n (f := capRow H n) (g := fun _ => 1) (fun _ => min_le_left _ _)).trans_eq
    (mean_const _ _)

lemma trial_scale (H : ℝ) (n : ℕ) : trial H n ≤ H := by
  have hh := mean_le n (f := capRow H n) (g := fun v => H * tilt n v)
    (fun _ => min_le_right _ _)
  rwa [mean_mul,tilt_mean,mul_one] at hh

lemma cap_split {H : ℝ} (h : 0 ≤ H) (n v : ℕ) :
    capRow (H/4) (n+1) (2*v) ≤ capRow H (n+1) v ∧
    capRow H (n+1) v ≤ capRow (H/4) (n+1) (2*v) + branch (capRow (H*(9/4)) n) v := by
  let x := H/4 * tilt (n+1) (2*v)
  let y := H*(9/4) * branch (tilt n) v
  have hx : 0 ≤ x := mul_nonneg (by positivity) (tilt_nonneg _ _)
  have hy : 0 ≤ y := by
    apply mul_nonneg (by positivity)
    unfold branch
    split
    · exact tilt_nonneg _ _
    exact le_rfl
  have he : capRow H (n+1) v = min 1 (x+y) := by
    rw [capRow,tilt_step n v]
    unfold x y
    congr 1
    ring
  have hb : branch (capRow (H*(9/4)) n) v = min 1 y := by
    unfold y branch capRow
    split <;> simp
  rw [he,hb]
  change min 1 x ≤ min 1 (x+y) ∧ min 1 (x+y) ≤ min 1 x + min 1 y
  exact ⟨min_le_min le_rfl (le_add_of_nonneg_right hy),by
    rcases le_total x 1 with hx'|hx'
    · rw [min_eq_right hx']
      rcases le_total y 1 with hy'|hy'
      · rw [min_eq_right hy']; exact min_le_right _ _
      rw [min_eq_left hy']
      exact (min_le_left _ _).trans (le_add_of_nonneg_left hx)
    rw [min_eq_left hx']
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hy))⟩

lemma trial_step {H : ℝ} (h : 0 ≤ H) (n : ℕ) :
    trial (H/4) (n+1) ≤ trial H (n+1) ∧
    trial H (n+1) ≤ trial (H/4) (n+1) + trial (H*(9/4)) n / 3 := by
  have h1 := mean_le (n+1) fun v => (cap_split h n v).1
  have h2 := mean_le (n+1) fun v => (cap_split h n v).2
  rw [mean_double (cap_level _ _)] at h1
  rw [mean_add,mean_double (cap_level _ _),mean_branch (cap_level _ _)] at h2
  exact ⟨h1,h2⟩

end
end Energy.Front

/-! Applying the centered recurrence to the tilted Syracuse law. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

open Entropy

def bump (t : ℝ) (n : ℕ) (x : ℝ) := exp (divergence t*n + log 4*x)
def height (t : ℝ) (n : ℕ) (x : ℝ) := exp (-speed t*x) * trial (bump t n x) n

variable {t : ℝ}

lemma move_hit (h : Critical t) (n : ℕ) (x : ℝ) :
    bump t n (x+(1-t)/t) = bump t (n+1) x * (9/4) := by
  rw [bump,bump,show (9/4:ℝ) = exp (log (9/4)) by rw [exp_log (by norm_num)],← exp_add]
  congr 1
  push_cast
  linarith only [jump_log h]

lemma move_wait (t : ℝ) (n : ℕ) (x : ℝ) : bump t n (x-1) = bump t n x / 4 := by
  rw [bump,bump,show divergence t*n + log 4*(x-1) = divergence t*n + log 4*x-log 4 by ring,
    exp_sub,exp_log (by norm_num)]

lemma step_height (h : Critical t) (n : ℕ) (x : ℝ) :
    (1-t)*height t (n+1) (x-1) ≤ height t (n+1) x ∧
    height t (n+1) x ≤ (1-t)*height t (n+1) (x-1) + t*height t n (x+(1-t)/t) := by
  have ht := (critical_range h).1
  have hw : (1-t)*exp (-speed t*(x-1)) = exp (-speed t*x) := by
    rw [← wait_exp h,← exp_add]
    congr 1
    ring
  have hj : t*exp (-speed t*(x+(1-t)/t)) = exp (-speed t*x) / 3 := by
    rw [show -speed t*(x+(1-t)/t) = -speed t*x - speed t*((1-t)/t) by ring,
      exp_sub,jump_exp h]
    field_simp
  obtain ⟨ha,hb⟩ := trial_step (show 0 ≤ bump t (n+1) x from (exp_pos _).le) n
  unfold height
  rw [← mul_assoc,hw,← mul_assoc t,hj,move_wait,move_hit h]
  refine ⟨mul_le_mul_of_nonneg_left ha (exp_pos _).le,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hb (exp_pos (-speed t*x)).le]

lemma height_left (t : ℝ) (n : ℕ) (x : ℝ) :
    height t n x ≤ exp (divergence t*n) * exp ((log 4-speed t)*x) := by
  apply (mul_le_mul_of_nonneg_left (trial_scale (bump t n x) n)
    (exp_pos (-speed t*x)).le).trans_eq
  rw [bump,← exp_add,← exp_add]
  congr 1
  ring

def atThreshold (h : Critical t) : Evolution where
  a := 1-t
  c := (1-t)/t
  w := speed t
  u := log 4-speed t
  f := height t
  a_lo := by linarith [h.1.2]
  a_hi := by linarith [h.1.1]
  center := by
    have := (critical_range h).1
    rw [sub_sub_cancel,mul_div_cancel₀ _ this.ne']
  hw := speed_pos h
  hu := sub_pos.mpr (speed_lt h)
  nn := fun n x => mul_nonneg (exp_pos _).le (trial_nn (exp_pos _).le n)
  mono := fun n x => (step_height h n x).1
  step := fun n x => by simpa only [sub_sub_cancel] using (step_height h n x).2
  initial := fun x => by simpa using height_left t 0 x
  right := fun n x => mul_le_of_le_one_right (exp_pos _).le (trial_one _ _)
  left := fun n => ⟨_,exp_pos _,height_left t n⟩

theorem cutoff (h : Critical t) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (z : ℝ), 0 ≤ z →
      trial (scaleAt t n * exp (-log 4*z)) n ≤ B*(1+z)*exp (-speed t*z) := by
  let e := atThreshold h
  obtain ⟨B,hB,hb⟩ := e.near
  refine ⟨B,hB,fun n z hz => ?_⟩
  have ht : exp (-speed t * e.top n) = 1/rad n^3 := e.top_exp n
  have hs := rad_pos n
  have he : bump t n (e.top n-z) = scaleAt t n * exp (-log 4*z) := by
    rw [bump,scaleAt,← exp_add,correction_eq h]
    congr 1
    change divergence t * n + log 4 * (3/(2*speed t)*log (n+1)-z) = _
    ring
  have hu := hb n z hz
  change exp (-speed t*(e.top n-z))*trial (bump t n (e.top n-z)) n ≤ B*(1+z)/rad n^3 at hu
  rw [he,show -speed t*(e.top n-z) = -speed t*e.top n - (-speed t*z) by ring,
    exp_sub,ht] at hu
  field_simp at hu
  ring_nf at hu ⊢
  exact hu

end
end Energy.Front
