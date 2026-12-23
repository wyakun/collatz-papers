module

public import Collatz.Oscillation.Size
public import Collatz.HigherProfile.Totals
public import Collatz.SquareProfile.Totals

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

open HigherProfile (coeff coeff_pos rescale rescale_pos)

variable {d n : ℕ} {q v : ℝ}

def bias (d : ℕ) := if d = 2 then Rates.slope else qd d

def anchor (d : ℕ) := if d = 2 then (1:ℝ) else noRise (qd d)

def factorA (d : ℕ) :=
  if d = 2 then (1-Z slope)*(1-rho 2 slope)*A₂ else 1-Z (qd d)

def factorL (d : ℕ) := if d = 2 then D₂*A₂ else coeff d

def cdf (d : ℕ) (u : ℝ) := if d = 2 then standard.U u else psi (qd d) u

lemma bias_tilt (hd : 2 ≤ d) : Tilt (bias d) := by
  unfold bias
  split
  · exact tilt_slope
  exact tilt_qd (by omega)

lemma bias_le (hd : 2 ≤ d) : bias d ≤ Rates.slope := by
  unfold bias
  split
  · exact le_rfl
  exact (qd_lt_slope (by omega)).le

lemma rate_eq (hd : 2 ≤ d) : J (bias d) = rate d := by
  unfold bias
  split
  · subst d; exact J_square
  exact J_higher (by omega)

lemma anchor_pos (hd : 2 ≤ d) : 0 < anchor d := by
  unfold anchor
  split
  · exact one_pos
  exact noRise_pos (tilt_qd (by omega)).bias (qd_lt_slope (by omega))

lemma factorA_pos (hd : 2 ≤ d) : 0 < factorA d := by
  unfold factorA
  split
  · exact mul_pos (mul_pos tilt_slope.odds.compl.1 geometric_square.compl.1) A₂_pos
  exact (tilt_qd (by omega)).odds.compl.1

lemma factorL_pos (hd : 2 ≤ d) : 0 < factorL d := by
  unfold factorL
  split
  · exact mul_pos D₂_pos A₂_pos
  exact coeff_pos (by omega)

lemma cdf_series (hd : 2 ≤ d) (u : ℝ) :
    cdf d u = anchor d * ∑' n, upto (bias d) u n := by
  rcases hd.eq_or_lt with rfl|h
  · simp [cdf,anchor,bias,upto_standard,U]
  simp only [cdf,anchor,bias,ite_eq_right h.ne']
  exact psi_series (tilt_qd h).bias (qd_lt_slope h) _

lemma cdf_sum (hd : 2 ≤ d) (u : ℝ) : Summable (upto (bias d) u) := by
  rcases hd.eq_or_lt with rfl|h
  · simpa only [bias,ite_true,show upto slope u = standard.part u from funext (upto_standard u)]
      using part_sum regular_standard u
  simp only [bias,ite_eq_right h.ne']
  exact upto_sum (tilt_qd h).bias (qd_lt_slope h) u

/-- The n = 0 coefficient is used only to encode the constant term. -/
def jump (d n : ℕ) := factorA d * anchor d * massAt (bias d) n

def base (d : ℕ) := Z (bias d) / (1-Z (bias d)) * ∑' n, jump d n

def tau (i : ℕ) := phase (i+1)

def jumps (d i : ℕ) := jump d (i+1)

def step (w : ℕ → ℝ) (v : ℝ) := ∑' i, if tau i < v then w i else 0

def curve (d : ℕ) (v : ℝ) := base d + step (jumps d) v

def profile (d : ℕ) (v : ℝ) := factorL d / factorA d * Z (bias d) ^ v * curve d v

lemma jump_pos (hd : 2 ≤ d) (n : ℕ) : 0 < jump d n :=
  mul_pos (mul_pos (factorA_pos hd) (anchor_pos hd)) (massAt_pos (bias_tilt hd) _)

lemma jump_sum (hd : 2 ≤ d) : Summable (jump d) :=
  (massAt_sum (bias_tilt hd) (bias_le hd)).mul_left _

lemma jumps_sum (hd : 2 ≤ d) : Summable (jumps d) :=
  (summable_nat_add_iff 1).mpr (jump_sum hd)

lemma base_pos (hd : 2 ≤ d) : 0 < base d :=
  mul_pos (div_pos (bias_tilt hd).odds.1 (bias_tilt hd).odds.compl.1)
    ((jump_sum hd).tsum_pos (fun n => (jump_pos hd n).le) 0 (jump_pos hd _))

theorem jump_formula (hd : 2 ≤ d) (n : ℕ) :
    jump d n = factorA d * anchor d * exp ((n:ℝ)*rate d) *
      Z (bias d) ^ (-phase n) * positiveMass (1/2) n := by
  rw [jump,massAt_eq (bias_tilt hd),rate_eq hd]
  ring

theorem jump_asymptotic (hd : 2 ≤ d) :
    SameOrder (jump d) (fun n => exp (-(n:ℝ)*(rate 2-rate d)) / ((n:ℝ)*√(n:ℝ))) := by
  obtain ⟨l,u,hl,hu,h⟩ := massAt_asymptotic (bias_tilt hd)
  have ha := mul_pos (factorA_pos hd) (anchor_pos hd)
  simp only [delta,rate_eq hd] at h
  refine ⟨_,_,mul_pos ha hl,mul_pos ha hu,?_⟩
  filter_upwards [h] with n hn
  rw [mul_assoc _ l,mul_assoc _ u,jump]
  exact ⟨hn.1,mul_le_mul_of_nonneg_left hn.2.1 ha.le,mul_le_mul_of_nonneg_left hn.2.2 ha.le⟩

lemma switch_pos (hq : Tilt q) (u v : ℝ) : 0 < switch q u v :=
  add_pos_of_pos_of_nonneg (div_pos hq.odds.1 hq.odds.compl.1) (by split <;> norm_num)

lemma switch_sum {w : ℕ → ℝ} (hs : Summable w) (hw : ∀ n, 0 ≤ w n)
    (hq : Tilt q) (v : ℝ) :
    Summable fun n => w n * switch q (phase n) v := by
  refine (hs.mul_right (Z q / (1-Z q) + 1)).of_nonneg_of_le
    (fun n => mul_nonneg (hw n) (switch_pos hq _ _).le) ?_
  intro n
  apply mul_le_mul_of_nonneg_left _ (hw n)
  unfold switch
  split <;> simp

lemma double_sum (hq : Tilt q) (hl : q ≤ slope) (hv : 0 < v) (hv' : v ≤ 1) :
    Summable (Function.uncurry fun n (h : ℕ) => Z q^h * upto q (h+v) n) := by
  apply (summable_prod_of_nonneg (fun _ => mul_nonneg (pow_pos hq.odds.1 _).le
    (upto_nonneg hq.bias _ _))).mpr
  simp only [upto_series hq hv hv']
  refine ⟨fun n => ?_,switch_sum (massAt_sum hq hl) (massAt_nonneg hq) hq v⟩
  refine ((summable_geometric_of_lt_one hq.odds.1.le hq.odds.2).mul_right
    (positiveMass q n)).of_nonneg_of_le ?_ ?_
  · exact fun h => mul_nonneg (pow_pos hq.odds.1 h).le (upto_nonneg hq.bias _ _)
  exact fun h => mul_le_mul_of_nonneg_left (upto_le hq.bias _ _) (pow_pos hq.odds.1 h).le

lemma step_sum {w : ℕ → ℝ} (hs : Summable w) (hw : ∀ i, 0 ≤ w i) (v : ℝ) :
    Summable fun i => if tau i < v then w i else 0 := by
  refine hs.of_nonneg_of_le ?_ ?_ <;> intro i <;> split <;> simp [hw i]

lemma curve_eq (hd : 2 ≤ d) (hv : v ≤ 1) :
    curve d v = ∑' n, jump d n * switch (bias d) (phase n) v := by
  let S := fun n => if phase n < v then jump d n else 0
  have hs : Summable S := by
    refine (jump_sum hd).of_nonneg_of_le ?_ ?_ <;> intro n <;>
      simp only [S] <;> split <;> simp [(jump_pos hd n).le]
  have he : ∑' n, S n = step (jumps d) v := by
    rw [hs.tsum_eq_zero_add,show S 0 = 0 by simp [S,phase_zero,not_lt.mpr hv],zero_add]
    rfl
  rw [curve,base,← he,← tsum_mul_left,← ((jump_sum hd).mul_left _).tsum_add hs]
  apply tsum_congr
  intro n
  simp only [S,switch]
  split <;> ring

theorem curve_formula (hd : 2 ≤ d) (hv : 0 < v) (hv' : v ≤ 1) :
    curve d v = factorA d * ∑' h : ℕ, Z (bias d)^h * cdf d (h+v) := by
  have hs := double_sum (bias_tilt hd) (bias_le hd) hv hv'
  simp only [cdf_series hd,mul_left_comm (Z (bias d)^_) (anchor d)]
  rw [tsum_mul_left]
  have ht (h : ℕ) : Z (bias d)^h * ∑' n, upto (bias d) (h+v) n =
      ∑' n, Z (bias d)^h * upto (bias d) (h+v) n := tsum_mul_left.symm
  simp_rw [ht]
  rw [hs.tsum_comm,curve_eq hd hv',← mul_assoc,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [upto_series (bias_tilt hd) hv hv',jump,← mul_assoc]

theorem profile_formula (hd : 2 ≤ d) (hv : 0 < v) (hv' : v ≤ 1) :
    profile d v = factorL d * ∑' h : ℕ, Z (bias d) ^ ((h:ℝ)+v) * cdf d (h+v) := by
  rw [profile,curve_formula hd hv hv']
  have hz := (bias_tilt hd).odds.1
  have he (h : ℕ) : Z (bias d) ^ ((h:ℝ)+v) * cdf d (h+v) =
      Z (bias d)^v * (Z (bias d)^h * cdf d (h+v)) := by
    rw [rpow_add hz,rpow_natCast]
    ring
  simp_rw [he]
  rw [tsum_mul_left]
  have hp := factorA_pos hd
  field_simp

def ceiling (d : ℕ) := base d + ∑' i, jumps d i

lemma curve_bounds (hd : 2 ≤ d) (v : ℝ) : base d ≤ curve d v ∧ curve d v ≤ ceiling d := by
  have hp : ∀ i, 0 ≤ jumps d i := fun _ => (jump_pos hd _).le
  constructor
  · exact le_add_of_nonneg_right (tsum_nonneg fun i => by split <;> simp [hp i])
  exact add_le_add le_rfl ((step_sum (jumps_sum hd) hp v).tsum_le_tsum
    (fun i => by split <;> simp [hp i]) (jumps_sum hd))

lemma curve_pos (hd : 2 ≤ d) (v : ℝ) : 0 < curve d v :=
  (base_pos hd).trans_le (curve_bounds hd v).1

lemma ceiling_pos (hd : 2 ≤ d) : 0 < ceiling d :=
  (curve_pos hd 1).trans_le (curve_bounds hd 1).2

theorem profile_bounds (hd : 2 ≤ d) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    factorL d / factorA d * Z (bias d) * base d ≤ profile d v ∧
      profile d v ≤ factorL d / factorA d * ceiling d := by
  have hz := (bias_tilt hd).odds
  have hc := div_pos (factorL_pos hd) (factorA_pos hd)
  have hp : 0 < Z (bias d)^v := rpow_pos_of_pos hz.1 _
  have hw : Z (bias d) ≤ Z (bias d) ^ v := by
    simpa using rpow_le_rpow_of_exponent_ge hz.1 hz.2.le hv'
  exact ⟨mul_le_mul (mul_le_mul_of_nonneg_left hw hc.le) (curve_bounds hd v).1
    (base_pos hd).le (mul_pos hc hp).le, mul_le_mul
      (mul_le_of_le_one_right hc.le (rpow_le_one hz.1.le hz.2.le hv))
      (curve_bounds hd v).2 (curve_pos hd v).le hc.le⟩

end

end Collatz.Oscillation
