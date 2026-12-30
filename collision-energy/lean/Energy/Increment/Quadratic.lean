module

public import Energy.Increment.Stairs

@[expose] public section

/-! Perturb the staircase by a small quadratic function. The adjoint
step takes the linear statistic at one level to the next and subtracts
one from the quadratic statistic. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real
noncomputable section

def boxSize (k : ℕ) := (rangeSlope+3)*scale k

lemma boxSize_pos (k : ℕ) : 0 < boxSize k :=
  mul_pos (by linarith [rangeSlope_pos]) (scale_pos k)

lemma boxSize_mono : Monotone boxSize := fun _ _ h =>
  mul_le_mul_of_nonneg_left (scale_mono h) (by linarith [rangeSlope_pos])

def safe (k : ℕ) (t : ℝ) := |t| * (2*boxSize k) ≤ 1

lemma safe_down {k l : ℕ} {t : ℝ} (h : safe l t) (hl : k ≤ l) : safe k t :=
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (boxSize_mono hl)
    (by norm_num : (0:ℝ) ≤ 2)) (abs_nonneg t)).trans h

def quad (s t x : ℝ) := s*x + t*x^2

lemma quad_factor {k : ℕ} {t x y : ℝ} (ht : safe k t)
    (hx : |x| ≤ boxSize k) (hy : |y| ≤ boxSize k) : |t*(x+y)| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (by linarith [abs_add_le x y] :
    |x+y| ≤ 2*boxSize k) (abs_nonneg _)).trans ht

lemma quad_sub (s t x y : ℝ) : quad s t x - quad s t y = (s+t*(x+y))*(x-y) := by
  unfold quad
  ring

lemma quad_lip {k : ℕ} {s t x y : ℝ} (hs : |s| = 1) (ht : safe k t)
    (hx : |x| ≤ boxSize k) (hy : |y| ≤ boxSize k) : |quad s t x - quad s t y| ≤ 2*|x-y| := by
  rw [quad_sub,abs_mul]
  have hm := (abs_add_le s (t*(x+y))).trans (add_le_add hs.le (quad_factor ht hx hy))
  exact mul_le_mul_of_nonneg_right (by linarith only [hm]) (abs_nonneg _)

lemma quad_order {k : ℕ} {s t x y : ℝ} (hs : |s| = 1) (ht : safe k t)
    (hx : |x| ≤ boxSize k) (hy : |y| ≤ boxSize k) (h : s*x ≤ s*y) :
    quad s t x ≤ quad s t y := by
  have hh := abs_le.mp (quad_factor ht hx hy)
  rw [← sub_nonpos,quad_sub]
  rcases le_total 0 s with hp|hn
  · rw [abs_of_nonneg hp] at hs
    rw [hs] at h ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  rw [abs_of_nonpos hn] at hs
  have he : s = -1 := by linarith
  rw [he] at h ⊢
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

lemma soft_box {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) {k : ℕ} (u : ℝ) {x : ℝ}
    (hx : |x| ≤ rangeSlope*scale k) : |soft δ k u x| ≤ boxSize k := by
  apply (soft_size hd hu _ _ _).trans
  unfold boxSize
  linarith [scale_one k]

lemma stair_box {k : ℕ} (u : ℝ) {v : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    |phaseSum k u (value k v) + δ| ≤ boxSize k := by
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg hd]
  unfold boxSize
  linarith [phaseSum_bound k v u,scale_one k]

def testQuad (k : ℕ) (s t δ u x : ℝ) := quad s t (soft δ k u x) - t*k

lemma quad_step (k : ℕ) (s t δ u : ℝ) : step (testQuad k s t δ u) = testQuad (k+1) s t δ u := by
  funext x
  unfold step testQuad quad
  rw [(soft_translate δ k u x).1,(soft_translate δ k u x).2]
  push_cast
  ring

lemma quad_control {k : ℕ} {s t δ : ℝ} (hs : |s| = 1) (ht : safe k t)
    (hd : 0 < δ) (hu : δ ≤ 1) (u : ℝ) :
    Control (centered k (testQuad k s t δ u)) k ((3/δ) * (factor * scale k)) := by
  apply centered_lip (by positivity)
  intro x y hx hy
  unfold testQuad
  rw [sub_sub_sub_cancel_right]
  apply (quad_lip hs ht (soft_box hd hu u hx) (soft_box hd hu u hy)).trans
  apply (mul_le_mul_of_nonneg_left (soft_lip hd hu k u y x) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact (by ring : 2*(3/2/δ*|x-y|) = 3/δ*|x-y|).le

def smoothScore (p : ℕ → Row) (k : ℕ) (s t δ u : ℝ) := statistic p k (testQuad k s t δ u)

lemma smooth_change (hm : Mixing) (hP : PairMoment) {K : ℝ} (hK : Uniform K)
    {p : ℕ → Row} (hp : Family p) {k : ℕ} {s t δ : ℝ} (hs : |s| = 1) (ht : safe k t)
    (hd : 0 < δ) (hu : δ ≤ 1) (u : ℝ) :
    |smoothScore p (k+1) s t δ u - smoothScore p k s t δ u| ≤
      (3/δ)*(factor*scale k)*|budget K k| := by
  have h (d : ℕ) : |smoothScore (weight d) (k+1) s t δ u - smoothScore (weight d) k s t δ u| ≤
      (3/δ)*(factor*scale k)*|budget K k| := by
    have hh := quad_control hs ht hd hu u
    have hv := (probe_step hm hP hK d k hh).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hh.nn)
    rw [centered_step,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),deviation,quad_step] at hv
    exact (show |avg d (k+1) (testQuad (k+1) s t δ u) - avg d k (testQuad k s t δ u)| ≤ _
      from (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 3)).trans hv)
  rcases hp with rfl|⟨d,rfl⟩
  · exact le_of_tendsto (((statistic_limit hm hP (k+1) (testQuad (k+1) s t δ u)).sub
      (statistic_limit hm hP k (testQuad k s t δ u))).abs) (Filter.Eventually.of_forall h)
  exact h d

end
end Energy.Increment.Grid
