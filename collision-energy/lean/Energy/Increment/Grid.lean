module

public import Energy.Increment.GridError
public import Energy.Increment.Clock

@[expose] public section

/-! A maximum principle in the number of failures. The tails at
lattice points include neither the mass at the cut nor a half atom. -/

namespace Energy.Increment.Grid
open Gaussian Real Finset Filter Topology
noncomputable section

def cumulative (n j : ℕ) := ∑ i ∈ range j, nb n i

lemma cumulative_limit (n : ℕ) : Tendsto (cumulative n) atTop (𝓝 1) := by
  have hs : Summable (nb n) := by simpa only [Fits,mul_one] using fits_one n
  have hh : (∑' j, nb n j) = 1 := by simpa only [expect,mul_one] using total n
  rw [← hh]
  exact hs.hasSum.tendsto_sum_nat

lemma advance (n j : ℕ) : cumulative n (j+1) = cumulative n j + nb n j :=
  sum_range_succ _ _

def recOp (n : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  left (r n) (point n (j+1)) * (f (j+2)-f (j+1)) +
  right (r n) (point n (j+1)) * (f j-f (j+1))

lemma rec_eq (n j : ℕ) (f : ℝ → ℝ) :
    recOp n (fun i => f (point n i)) j = op (r n) f (point n (j+1)) := by
  have he : point n (j+1)+3*r n = point n j := by rw [next_point,sub_add_cancel]
  rw [recOp,op,he,next_point n (j+1)]

lemma rec_coeff {n : ℕ} (hn : 0 < n) (j : ℕ) :
    left (r n) (point n (j+1)) = 3*r n^2 * (4*((j:ℝ)+1)) ∧
    right (r n) (point n (j+1)) = 3*r n^2 * ((n:ℝ)+j) := by
  unfold left right point
  push_cast
  constructor <;> linarith only [r_sq hn]

lemma rec_zero {n : ℕ} (hn : 0 < n) (j : ℕ) : recOp n (cumulative n) j = 0 := by
  obtain ⟨ha,hb⟩ := rec_coeff hn j
  rw [recOp,ha,hb,advance n (j+1),advance n j]
  linarith only [congrArg (fun t => 3*r n^2*t) (nb_ratio n j)]

lemma principle {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (hf : f 0 ≤ 0)
    (ht : ∀ᶠ j : ℕ in atTop, f j ≤ 0) (he : ∀ j, 0 < recOp n f j) :
    ∀ j, f j ≤ 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (N+1)) f ⟨0,by simp⟩
  intro j
  by_contra! hj
  have hu : j < N := lt_of_not_ge (fun h => (hj.not_ge (hN j h)))
  have hp := hj.trans_le (hm j (mem_range.mpr (by omega)))
  have hx : ∀ k, f k ≤ f i := by
    intro k
    rcases lt_or_ge k N with hk|hk
    · exact hm k (mem_range.mpr (by omega))
    exact (hN k hk).trans hp.le
  cases i with
  | zero => exact hp.not_ge hf
  | succ i =>
    obtain ⟨ha,hb⟩ := rec_coeff hn i
    have hs := he i
    rw [recOp,ha,hb] at hs
    exact hs.not_ge (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hx (i+2))))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hx i))))

lemma endpoint : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → 3*r n ≤ 1/4 →
    ∀ z : ℝ, point n 0 ≤ z →
      |approx (r n) z| ≤ C*r n^2 ∧ |1 - approx (r n) (-z)| ≤ C*r n^2 := by
  obtain ⟨A,hA,ha⟩ := hermite_decay.bound
  obtain ⟨B,hB,hb⟩ := corr_decay 2
  refine ⟨16*(A+B),by positivity,fun n hn ht z hz => ?_⟩
  have hr := r_pos hn
  have hh : 1/4 ≤ r n*z := by
    have hg := mul_le_mul_of_nonneg_left hz hr.le
    simp only [point,Nat.cast_zero,mul_zero,sub_zero] at hg
    linarith only [hg,r_sq hn]
  have h0 := pos_of_mul_pos_right (show 0 < r n*z by linarith) hr.le
  have hw : 1 ≤ 16*(r n)^2*z^2 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hh 2]
  have hx : z^2 * upper z ≤ A := by
    have h₁' := psi_nn z
    rw [psi_eq] at h₁'
    have h₂' := (le_abs_self _).trans (ha z)
    unfold hermite at h₂'
    linarith only [mul_nonneg h0.le h₁',h₂']
  have hc : |z^2*corr z| ≤ B := hb z
  have he : |z^2*corr (-z)| ≤ B := by simpa only [neg_sq] using hb (-z)
  have hq := upper_symm z
  have bound (u : ℝ) (hu : |z^2*u| ≤ B) : |r n*u| ≤ 16*r n^2*B := by
    have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ 16*r n^2 by positivity)
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at h
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_right (show r n ≤ 16*r n^2*z^2 by linarith)
      (abs_nonneg _)).trans (by rw [mul_assoc]; exact h)
  have hb' := bound _ hc
  have hb'' := bound _ he
  have ha' : upper z ≤ 16*r n^2*A := by
    linarith only [mul_le_mul_of_nonneg_right hw (upper_nn z),
      mul_le_mul_of_nonneg_left hx (sq_nonneg (r n))]
  unfold approx
  rw [abs_le] at hb' hb''
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [hb',hb'',ha',hq,upper_nn z,mul_nonneg hA (sq_nonneg (r n))]

def barrier (C A t z : ℝ) := (C+1)*t^2 + 4*(A+1)*t^2*pulse z

lemma barrier_bounds {A : ℝ} (hA : 0 ≤ A) (C t z : ℝ) :
    (C+1)*t^2 ≤ barrier C A t z ∧ barrier C A t z ≤ (C+1+4*(A+1))*t^2 := by
  unfold barrier
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (pulse_unit z).1.le),
    by
      rw [add_mul (C+1)]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (pulse_unit z).2)⟩

lemma strong {A : ℝ} (hA : 0 ≤ A) (C t z : ℝ) (ht : 0 < t) (hu : 3*t ≤ 1/4)
    (hh : |op t (approx t) z| ≤ A*t^4/denom z) :
    op t (barrier C A t) z < -|op t (approx t) z| := by
  have he : op t (barrier C A t) z = 4*(A+1)*t^2*op t pulse z := by
    unfold op barrier
    ring
  rw [he]
  apply lt_of_lt_of_le _ (neg_le_neg hh)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pulse_step t z ht.le hu) (by positivity)) _
  rw [show 4*(A+1)*t^2*(-(t^2/4)/denom z) = -((A+1)*t^4/denom z) by ring]
  exact neg_lt_neg (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by linarith) (by positivity)) (denom_pos z))

theorem lattice : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0 < n → 3*r n ≤ 1/4 →
    ∀ j, |cumulative n j - approx (r n) (point n j)| ≤ B*r n^2 := by
  obtain ⟨C,hC,h⟩ := endpoint
  obtain ⟨A,hA,ha⟩ := residual
  refine ⟨C+1+4*(A+1),by positivity,fun n hn ht => ?_⟩
  let E (j : ℕ) := cumulative n j - approx (r n) (point n j)
  let B (j : ℕ) := barrier C A (r n) (point n j)
  have hr := r_pos hn
  have h0 : |E 0| ≤ B 0 := by
    apply le_trans _ (barrier_bounds hA _ _ _).1
    simp only [E,cumulative,range_zero,sum_empty,zero_sub,abs_neg]
    exact (h n hn ht _ le_rfl).1.trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hu : ∀ᶠ j in atTop, |E j| ≤ B j := by
    have hl := ((cumulative_limit n).sub_const 1).abs
    rw [sub_self,abs_zero] at hl
    filter_upwards [hl.eventually_le_const (by positivity : 0 < r n^2),
      eventually_ge_atTop n] with j hj hj'
    have hp : point n 0 ≤ -point n j := by
      have hh : (n:ℝ) ≤ j := by exact_mod_cast hj'
      simp only [point,Nat.cast_zero,mul_zero,sub_zero]
      nlinarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    have h1 := (h n hn ht _ hp).2
    rw [neg_neg] at h1
    apply le_trans _ (barrier_bounds hA _ _ _).1
    exact (abs_sub_le _ 1 _).trans ((add_le_add hj h1).trans_eq (by ring))
  have he (j : ℕ) : recOp n E j = -op (r n) (approx (r n)) (point n (j+1)) := by
    rw [← rec_eq]
    have h1 := rec_zero hn j
    unfold recOp E at *
    linarith only [h1]
  have hc (j : ℕ) : recOp n B j < -|recOp n E j| := by
    rw [he,abs_neg]
    unfold B
    rw [rec_eq]
    exact strong hA C _ _ hr ht (ha _ _ hr.le ht)
  have hu' (j : ℕ) : E j - B j ≤ 0 := by
    apply principle hn _ (sub_nonpos.mpr (abs_le.mp h0).2)
      (hu.mono fun _ hj => sub_nonpos.mpr (abs_le.mp hj).2) _ j
    intro i
    have h1 := hc i
    have h2 := neg_le_abs (recOp n E i)
    unfold recOp at *
    linarith only [h1,h2]
  have hl' (j : ℕ) : -E j - B j ≤ 0 := by
    apply principle hn (fun i => -E i - B i) (by linarith [(abs_le.mp h0).1])
      (hu.mono fun _ hj => by linarith [(abs_le.mp hj).1]) _ j
    intro i
    have h1 := hc i
    have h2 := le_abs_self (recOp n E i)
    unfold recOp at *
    linarith only [h1,h2]
  intro j
  apply le_trans _ (barrier_bounds hA C (r n) (point n j)).2
  change |E j| ≤ B j
  rw [abs_le]
  constructor <;> linarith only [hl' j,hu' j]

end
end Energy.Increment.Grid
