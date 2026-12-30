module

public import Energy.Front.Uniform

@[expose] public section

/-! A quadratic comparison on a strip of width √(n+1). -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

def arc (r z : ℝ) := (z+1) * (80*r-16*(z+1))
def wall (A : ℝ) (n j : ℕ) (z : ℝ) :=
  rad n + 2*A*(4*((n:ℝ)-j) + arc (rad n) z)

lemma arc_nn {r z : ℝ} (hr : 1 ≤ r) (hl : -1 ≤ z) (hu : z ≤ r+1) :
    0 ≤ arc r z := by
  unfold arc
  exact mul_nonneg (by linarith) (by linarith)

lemma arc_large {r z : ℝ} (hr : 1 ≤ r) (hl : r ≤ z) (hu : z ≤ r+1) :
    r^2 ≤ arc r z := by
  rw [arc,sq]
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

namespace Evolution
variable (e : Evolution)

lemma wall_step {A : ℝ} (ha : 1 ≤ A) (n j : ℕ) (z : ℝ) :
    e.a*wall A n (j+1) (z+1) + (1-e.a)*wall A n j (z-e.c) ≤ wall A n (j+1) z := by
  have hn : 4*(1-e.a) ≤ 16*(e.a+(1-e.a)*e.c^2) := by
    linarith only [e.a_lo,mul_nonneg e.aq.le (sq_nonneg e.c)]
  have hj := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*A by linarith)
  have hc := congrArg (fun v => 2*A*(80*rad n - 32*(z+1))*v) e.center
  unfold wall arc
  push_cast
  linarith only [hj,hc]

lemma flat_rescale {A : ℝ} (ha : 1 ≤ A) (hf : ∀ (n : ℕ) x, e.f n x ≤ A / (n+1:ℝ))
    {n j : ℕ} (hj : n/2 ≤ j) (x : ℝ) :
    rad n ^ 4 * e.f j x ≤ 2*A * rad n ^ 2 := by
  have hk : (n:ℝ)+1 ≤ 2*((j:ℝ)+1) := by exact_mod_cast (show n+1 ≤ 2*(j+1) by omega)
  have hp : 0 ≤ A := by linarith
  have h0 := rad_pos n
  apply (mul_le_mul_of_nonneg_left (hf j x) (show 0 ≤ rad n ^ 4 by positivity)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),show 4 = 2*2 by rfl,pow_mul,rad_sq]
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ A * ((n:ℝ)+1) by positivity)]

lemma wall_base {A : ℝ} (ha : 1 ≤ A) (hf : ∀ (m : ℕ) x, e.f m x ≤ A / (m+1:ℝ))
    {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hl : -1 ≤ z) (hu : z ≤ rad n+1) :
    rad n ^ 4 * e.f (n/2) (e.top n - z) ≤ wall A n (n/2) z := by
  have h : (n:ℝ)+1 ≤ 4*((n:ℝ)-((n/2:ℕ):ℝ)) := by
    have h' : (n:ℝ)+1+4*((n/2:ℕ):ℝ) ≤ 4*n := by
      exact_mod_cast (show n+1+4*(n/2) ≤ 4*n by omega)
    linarith
  apply (e.flat_rescale ha hf le_rfl _).trans
  rw [wall,rad_sq]
  apply le_add_of_nonneg_of_le (rad_pos _).le
  exact mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_right
    (arc_nn (rad_one n) hl hu))) (by linarith)

lemma wall_right {A : ℝ} (ha : 1 ≤ A) {n j : ℕ} (hj : j ≤ n)
    {z : ℝ} (hl : -1 ≤ z) (hu : z ≤ 0) :
    rad n ^ 4 * e.f j (e.top n - z) ≤ wall A n j z := by
  have h0 := rad_pos n
  have hh := arc_nn (rad_one n) hl (show z ≤ rad n+1 by linarith)
  have ht : 0 ≤ (n:ℝ)-j := sub_nonneg.mpr (Nat.cast_le.mpr hj)
  have h1 := (e.right j (e.top n-z)).trans (exp_le_exp.mpr
    (show -e.w*(e.top n-z) ≤ -e.w*e.top n by nlinarith [e.hw]))
  rw [e.top_exp] at h1
  apply (mul_le_mul_of_nonneg_left h1 (show 0 ≤ rad n^4 by positivity)).trans
  rw [show rad n ^4 * (1/rad n^3) = rad n by field_simp,wall]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by positivity))

end Evolution

end
end Energy.Front

/-! Comparison with the quadratic function, including both lateral boundaries. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

namespace Evolution
variable (e : Evolution)

lemma wall_strip {A : ℝ} (ha : 1 ≤ A) (hf : ∀ (m : ℕ) x, e.f m x ≤ A / (m+1:ℝ))
    {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (h0 : n/2 ≤ j) (hj : j ≤ n)
    {z : ℝ} (hl : -1 ≤ z) (hu : z ≤ rad n+1) :
    rad n ^ 4 * e.f j (e.top n - z) ≤ wall A n j z := by
  induction j,h0 using Nat.le_induction generalizing z with
  | base => exact e.wall_base ha hf hn hl hu
  | succ j h0 ih =>
    have hrad := rad_pos n
    have hc := e.cp
    have hd := e.cu
    have far {z : ℝ} (hu : z ≤ rad n+1) (hr : rad n ≤ z) :
        rad n ^ 4 * e.f (j+1) (e.top n-z) ≤ wall A n (j+1) z := by
      apply (e.flat_rescale ha hf (h0.trans j.le_succ) _).trans
      rw [wall]
      apply le_add_of_nonneg_of_le hrad.le
      have hn' : ((j+1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr hj
      exact mul_le_mul_of_nonneg_left ((arc_large (rad_one n) hr hu).trans
        (le_add_of_nonneg_left (by linarith))) (by linarith)
    obtain ⟨k,hk⟩ := exists_nat_gt (rad n - z)
    induction k generalizing z with
    | zero =>
      have hr : rad n ≤ z := by push_cast at hk;linarith
      exact far hu hr
    | succ k hk' =>
      by_cases hz : rad n ≤ z
      · exact far hu hz
      rcases le_or_gt z 0 with hz0|hz0
      · exact e.wall_right ha hj hl hz0
      have h1 := hk' (z := z+1) (by linarith) (by linarith) (by push_cast at hk;linarith)
      have h2 := ih (z := z-e.c) (by omega) (by linarith) (by linarith)
      have ht := e.step j (e.top n - z)
      rw [show e.top n - z - 1 = e.top n - (z+1) by ring,
        show e.top n - z + e.c = e.top n - (z-e.c) by ring] at ht
      apply le_trans _ (e.wall_step ha n j z)
      linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ rad n ^ 4 by positivity),
        mul_le_mul_of_nonneg_left h1 e.ap.le,mul_le_mul_of_nonneg_left h2 e.aq.le]

theorem near :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (z : ℝ), 0 ≤ z →
      e.f n (e.top n - z) ≤ B * (1+z) / rad n^3 := by
  obtain ⟨A,ha,hf⟩ := e.flat
  have hp : 0 < A := by linarith
  refine ⟨1+160*A,by positivity,fun n z hz => ?_⟩
  have hr := rad_pos n
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    rw [rad_zero,one_pow,div_one]
    exact (e.bound _ _).trans (by nlinarith)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hr
  rw [show rad n * (e.f n (e.top n - z) * rad n ^ 3) =
    rad n ^ 4 * e.f n (e.top n-z) by ring]
  rcases le_or_gt z (rad n+1) with hu|hu
  · apply (e.wall_strip ha hf hn (Nat.div_le_self _ _) le_rfl (by linarith) hu).trans
    unfold wall arc
    linarith only [mul_nonneg hp.le (sq_nonneg (z+1)),mul_nonneg hr.le hz]
  apply (e.flat_rescale ha hf (Nat.div_le_self n 2) _).trans
  rw [show 2*A*rad n^2 = rad n*(2*A*rad n) by ring]
  apply mul_le_mul_of_nonneg_left _ hr.le
  nlinarith only [hp,hz,mul_le_mul_of_nonneg_left (show rad n ≤ z by linarith) hp.le]

end Evolution

end
end Energy.Front
