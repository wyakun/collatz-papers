module

public import Energy.Front.Grid

@[expose] public section

/-! A centered two-step inequality, allowing repeated moves within a layer. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

/-- The weight of the waiting move is a. Its displacement is -1,
and the other move, changing the layer, has displacement c.
The upper comparison uses both coefficients. The lower comparison
uses only the waiting move and is needed before squaring. -/
structure Evolution where
  a : ℝ
  c : ℝ
  w : ℝ
  u : ℝ
  f : ℕ → ℝ → ℝ
  a_lo : 1/4 ≤ a
  a_hi : a ≤ 1/2
  center : (1-a)*c = a
  hw : 0 < w
  hu : 0 < u
  nn : ∀ n x, 0 ≤ f n x
  mono : ∀ n x, a * f (n+1) (x-1) ≤ f (n+1) x
  step : ∀ n x, f (n+1) x ≤ a * f (n+1) (x-1) + (1-a) * f n (x+c)
  initial : ∀ x, f 0 x ≤ exp (u*x)
  right : ∀ n x, f n x ≤ exp (-w*x)
  left : ∀ n, ∃ C : ℝ, 0 < C ∧ ∀ x, f n x ≤ C * exp (u*x)

def rad (n : ℕ) : ℝ := √(n+1)

lemma rad_one (n : ℕ) : 1 ≤ rad n := by
  simpa only [sqrt_one,rad] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n+1 by simp)

lemma rad_pos (n : ℕ) : 0 < rad n := zero_lt_one.trans_le (rad_one n)

lemma rad_sq (n : ℕ) : rad n ^ 2 = n+1 := sq_sqrt (by positivity)

lemma rad_le {m n : ℕ} (h : m ≤ n) : rad m ≤ rad n := by
  unfold rad
  gcongr

@[simp] lemma rad_zero : rad 0 = 1 := by simp [rad]

namespace Evolution
variable (e : Evolution)

lemma ap : 0 < e.a := lt_of_lt_of_le (by norm_num) e.a_lo
lemma aq : 0 < 1-e.a := by linarith [e.a_hi]
lemma cp : 0 < e.c := pos_of_mul_pos_right
  (show 0 < (1-e.a)*e.c by rw [e.center]; exact e.ap) e.aq.le

lemma cu : e.c ≤ 1 := by
  apply le_of_mul_le_mul_left _ e.aq
  linarith [e.center,e.a_hi]

def top (n : ℕ) := 3/(2*e.w)*log (n+1)

@[simp] lemma top_zero : e.top 0 = 0 := by simp [top]

lemma top_exp (n : ℕ) : exp (-e.w*e.top n) = 1/rad n^3 := by
  have hw := e.hw
  have hr := rad_pos n
  apply Real.log_injOn_pos (exp_pos _) (show (0:ℝ) < 1/rad n^3 by positivity)
  rw [log_exp,log_div one_ne_zero (by positivity),log_one,log_pow,rad,log_sqrt (by positivity)]
  unfold top
  push_cast
  field_simp
  ring

lemma top_mono (n : ℕ) : e.top n ≤ e.top (n+1) := by
  have := e.hw
  unfold top
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (by push_cast;linarith)) (by positivity)

lemma top_gap (n : ℕ) : e.top (n+1) - e.top n ≤ 3/(2*e.w) / rad n^2 := by
  have := e.hw
  rw [top,top,← mul_sub,rad_sq,← log_div (by positivity) (by positivity)]
  have hu := log_le_sub_one_of_pos (show (0:ℝ) < (((n+1:ℕ):ℝ)+1)/(n+1) by positivity)
  apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ 3/(2*e.w) by positivity)).trans_eq
  push_cast
  field_simp
  ring

lemma mass_sum (n : ℕ) (x : ℝ) : GridSum x (e.f n) := by
  obtain ⟨B,hB,hf⟩ := e.left n
  exact (grid_geom (z := 0) (e.nn n) e.hw e.hu zero_le_one hB.le
    (fun v _ => by simpa using e.right n v) (fun v _ => by simpa using hf v) x).1

/-- The repeated waiting step has a vanishing tail on each translated lattice. -/
lemma predecessor (n : ℕ) (x : ℝ) (i : ℤ) :
    ∃ k : ℤ, e.f (n+1) (x+i) ≤ e.f n (x+e.c+k) := by
  by_contra! h
  let g (k : ℕ) := i-(k:ℤ)
  have hi : Function.Injective g := by intro j k h';unfold g at h';omega
  have hu (k : ℕ) : e.f (n+1) (x+i) ≤ e.f (n+1) (x+g k) := by
    induction k with
    | zero => simp [g]
    | succ k ih =>
      have h1 := e.step n (x+g k)
      rw [← show x+g (k+1) = x+g k-1 by unfold g;push_cast;ring,
        add_right_comm x (g k:ℝ)] at h1
      apply le_of_mul_le_mul_left _ e.ap
      linarith only [h1,ih,mul_lt_mul_of_pos_left (h (g k)) e.aq]
  have hlim := (Summable.comp_injective (e.mass_sum (n+1) x) hi).tendsto_atTop_zero
  exact (h 0).not_ge ((ge_of_tendsto' hlim hu).trans (e.nn _ _))

lemma bound (n : ℕ) (x : ℝ) : e.f n x ≤ 1 := by
  induction n generalizing x with
  | zero =>
    rcases le_total 0 x with h|h
    · exact (e.right _ _).trans (exp_le_one_iff.mpr (by nlinarith [e.hw]))
    exact (e.initial _).trans (exp_le_one_iff.mpr (by nlinarith [e.hu]))
  | succ n ih =>
    obtain ⟨k,hk⟩ := e.predecessor n x 0
    simpa using hk.trans (ih (x+e.c+k))

end Evolution

end
end Energy.Front
