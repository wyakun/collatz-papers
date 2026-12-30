module

public import Energy.Projection.Comparison
public import Energy.Moment.Upgrade

@[expose] public section

/-! Common mass with a free multiplier. The one-step error after splitting
the first bit is controlled by the two mixed square roots. -/

namespace Energy
noncomputable section
open Real Filter Topology

def meetRow (H : ℝ) (n v : ℕ) := min (densitySq n v) (H * tilt n v)
def overlap (H : ℝ) (n : ℕ) := rowMean n (meetRow H n)

def crossRoot (n v : ℕ) :=
  rho n v * √(tilt (n+1) (3*v+1)) + rho (n+1) (3*v+1) * √(tilt n v)
def crossMean (n : ℕ) := rowMean n (crossRoot n)

lemma meet_level (H : ℝ) (n : ℕ) : Level n (meetRow H n) := by
  intro v
  rw [meetRow,meetRow,density_level n v,tilt_level n v]

lemma cross_level (n : ℕ) : Level n (crossRoot n) := by
  intro v
  rw [crossRoot,crossRoot,rho_periodic,tilt_level n v,mul_add,
    ← pow_succ',add_right_comm,tilt_level (n+1),rho_periodic]

lemma cross_nn (n v : ℕ) : 0 ≤ crossRoot n v :=
  add_nonneg (mul_nonneg (rho_nonneg _ _) (sqrt_nonneg _))
    (mul_nonneg (rho_nonneg _ _) (sqrt_nonneg _))

lemma root_le_rho (n v : ℕ) : √(tilt n v) ≤ rho n v := by
  have h := density_walk 0 n v
  rw [show densitySq 0 = (fun _ => 1) by funext u; simp [densitySq],zero_add] at h
  exact sqrt_le_iff.mpr ⟨rho_nonneg n v,h⟩

lemma meet_ineq {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let z := min ((x+y)^2) (u^2+v^2) - min (x^2) (u^2) - min (y^2) (v^2)
    0 ≤ z ∧ z ≤ 3*(x*v+y*u) := by
  dsimp only
  have hl := min_le_left ((x+y)^2) (u^2+v^2)
  have hr := min_le_right ((x+y)^2) (u^2+v^2)
  constructor
  · rw [sub_nonneg,le_sub_iff_add_le]
    refine le_min ?_ ?_
    · nlinarith [min_le_left (x^2) (u^2), min_le_left (y^2) (v^2)]
    linarith [min_le_right (x^2) (u^2), min_le_right (y^2) (v^2)]
  rcases le_total x u with h|h <;> rcases le_total y v with g|g
  · rw [min_eq_left (pow_le_pow_left₀ hx h 2),min_eq_left (pow_le_pow_left₀ hy g 2)]
    nlinarith
  · rw [min_eq_left (pow_le_pow_left₀ hx h 2),min_eq_right (pow_le_pow_left₀ hv g 2)]
    rcases le_total y u with e|e <;> nlinarith [sq_nonneg v]
  · rw [min_eq_right (pow_le_pow_left₀ hu h 2),min_eq_left (pow_le_pow_left₀ hy g 2)]
    rcases le_total x v with e|e <;> nlinarith [sq_nonneg u]
  rw [min_eq_right (pow_le_pow_left₀ hu h 2),min_eq_right (pow_le_pow_left₀ hv g 2)]
  nlinarith

lemma meet_point {H : ℝ} (hH : 0 ≤ H) (n v : ℕ) :
    let z := 4 * meetRow H (n+1) v - meetRow H (n+1) (2*v) - 9*branch (meetRow H n) v
    0 ≤ z ∧ z ≤ 9 * √H * branch (crossRoot n) v := by
  have hx : 0 ≤ branch (rho n) v := by
    unfold branch
    split
    · exact rho_nonneg _ _
    exact le_rfl
  have hy : 0 ≤ branch (tilt n) v := by
    unfold branch
    split
    · exact tilt_nonneg _ _
    exact le_rfl
  have hb := tilt_nonneg (n+1) (2*v)
  have h := meet_ineq (show 0 ≤ 3*branch (rho n) v by positivity) (rho_nonneg (n+1) (2*v))
    (show 0 ≤ 3*√H*√(branch (tilt n) v) by positivity)
    (show 0 ≤ √H*√(tilt (n+1) (2*v)) by positivity)
  have h1 : (3*branch (rho n) v + rho (n+1) (2*v)) = 2*rho (n+1) v := by
    linarith [rho_step n v]
  have h2 : (3*√H*√(branch (tilt n) v))^2 + (√H*√(tilt (n+1) (2*v)))^2 =
      4*(H*tilt (n+1) v) := by
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt hH,sq_sqrt hy,sq_sqrt hb,tilt_step n v]
    ring
  have h3 : min ((3*branch (rho n) v)^2) ((3*√H*√(branch (tilt n) v))^2) =
      9*branch (meetRow H n) v := by
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt hH,sq_sqrt hy]
    unfold branch
    split
    · rw [meetRow,densitySq,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 9),
        show (3:ℝ)^2=9 by norm_num,mul_assoc]
    norm_num
  have h4 : 3 * (3*branch (rho n) v * (√H*√(tilt (n+1) (2*v))) +
      rho (n+1) (2*v) * (3*√H*√(branch (tilt n) v))) =
      9 * √H * branch (crossRoot n) v := by
    unfold branch
    split
    · rename_i he
      have he' : 2*v=3*pre v+1 := by unfold pre;omega
      rw [he',crossRoot]
      ring
    simp
  dsimp only at h ⊢
  rw [h1,h2,h3,h4,mul_pow,mul_pow,sq_sqrt hH,sq_sqrt hb,
    show (2:ℝ)^2=4 by norm_num,← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4),
    sub_right_comm] at h
  exact h

theorem overlap_step {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    0 ≤ overlap H (n+1) - overlap H n ∧
      overlap H (n+1) - overlap H n ≤ √H * crossMean n := by
  have h := mean_nonneg (n+1) (fun v => (meet_point hH n v).1)
  have g := mean_le (n+1) (fun v => (meet_point hH n v).2)
  rw [mean_sub,mean_sub,mean_mul,mean_double (meet_level H (n+1)),
    mean_mul,mean_branch (meet_level H n)] at h g
  rw [mean_mul,mean_branch (cross_level n)] at g
  unfold overlap crossMean
  constructor <;> linarith

end
end Energy

/-! Uniform exponential error for arbitrary, possibly growing, multipliers. -/

namespace Energy
noncomputable section
open Real Filter Topology

lemma cross_cut {x y v R δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hle : v ≤ y) (hR : 1 ≤ R) (hd : 0 < δ) :
    x*v ≤ R^2 * v + (1/R)*x + (1/R^δ)*(x*y)^(1+δ) := by
  have hp := zero_lt_one.trans_le hR
  by_cases he : R ≤ x*y
  · apply le_add_of_nonneg_of_le (by positivity)
    exact (mul_le_mul_of_nonneg_left hle hx).trans (power_cut (mul_nonneg hx hy) hR hd he)
  apply le_add_of_le_of_nonneg _ (by positivity)
  rcases le_total x (R^2) with h|h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h hv) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  apply ((mul_le_mul_of_nonneg_left hle hx).trans (not_le.mp he).le).trans
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hp,← sq]
  exact h

theorem cross_estimate {R δ B : ℝ} (hR : 1 ≤ R) (hd : 0 < δ) (n : ℕ)
    (hB : rowMean n (fun v => pair n v ^ (1+δ)) ≤ B) :
    crossMean n ≤ 8*R^2*(99/100)^n + 4*(1/R) + 2*B*(1/R^δ) := by
  have hp := zero_lt_one.trans_le hR
  have h1 (v : ℕ) := cross_cut (rho_nonneg n v) (rho_nonneg (n+1) (3*v+1))
    (sqrt_nonneg _) (root_le_rho _ _) hR hd
  have h2 (v : ℕ) := cross_cut (rho_nonneg (n+1) (3*v+1)) (rho_nonneg n v)
    (sqrt_nonneg _) (root_le_rho _ _) hR hd
  have he (v : ℕ) : crossRoot n v ≤
      R^2 * (√(tilt (n+1) (3*v+1)) + √(tilt n v)) +
      (1/R) * (rho n v + rho (n+1) (3*v+1)) + 2*(1/R^δ)*(pair n v)^(1+δ) := by
    have h := h2 v
    rw [mul_comm (rho (n+1) (3*v+1)) (rho n v)] at h
    unfold crossRoot pair
    linarith [h1 v]
  refine (mean_le n he).trans ?_
  rw [mean_add,mean_add,mean_mul,mean_add,mean_mul,mean_add,mean_rho,mean_mul]
  have ha := (mean_odd (fun v => √(tilt (n+1) v)) n fun _ => sqrt_nonneg _).trans
    (mul_le_mul_of_nonneg_left (affinity_decay (n+1)) (by norm_num))
  rw [pow_succ] at ha
  have hb := mean_odd (rho (n+1)) n (rho_nonneg _)
  rw [mean_rho] at hb
  have hc := affinity_decay n
  unfold affinity at hc
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg R),
    mul_le_mul_of_nonneg_left hc (sq_nonneg R),mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 1/R by positivity),mul_le_mul_of_nonneg_left hB
    (show 0 ≤ 1/R^δ by positivity),show 0 ≤ R^2*(99/100:ℝ)^n by positivity]

theorem cross_fast (hp : PairMoment) : Fast crossMean := by
  obtain ⟨δ,hd,B,hB,hbound⟩ := hp
  let r : ℝ := 1001/1000
  have hr : 1 < r := by norm_num [r]
  have hr' := zero_lt_one.trans hr
  have hr2 := Real.one_lt_rpow hr hd
  have ha := Fast.geom (show 0 < r^2*(99/100:ℝ) by positivity) (by norm_num [r])
  have hb := Fast.geom (show 0 < 1/r by positivity) ((div_lt_one hr').mpr hr)
  have hc := Fast.geom (show 0 < 1/r^δ by positivity) ((div_lt_one (zero_lt_one.trans hr2)).mpr hr2)
  refine (((ha.const_mul (show (0:ℝ) ≤ 8 by norm_num)).add
    (hb.const_mul (show (0:ℝ) ≤ 4 by norm_num))).add
    (hc.const_mul (show 0 ≤ 2*B by positivity))).of_le ?_
  intro n
  apply (cross_estimate (one_le_pow₀ hr.le (n:=n)) hd n (hbound n)).trans
  rw [mul_pow,pow_right_comm _ 2 n,one_div_pow,one_div_pow,
    ← Real.rpow_natCast_mul hr'.le, mul_comm (n:ℝ) δ,
    Real.rpow_mul_natCast hr'.le]
  exact le_of_eq (by ring)

end
end Energy

/-! A limiting function of the multiplier alone. -/

namespace Energy
noncomputable section
open Real Filter Topology

def overlapLimit (H : ℝ) := ⨆ n, overlap H n

lemma overlap_nonneg {H : ℝ} (hH : 0 ≤ H) (n : ℕ) : 0 ≤ overlap H n :=
  mean_nonneg _ fun v => le_min (sq_nonneg _) (mul_nonneg hH (tilt_nonneg n v))

lemma overlap_bdd (H : ℝ) (n : ℕ) : overlap H n ≤ H := by
  have h := mean_le n (fun v => min_le_right (densitySq n v) (H*tilt n v))
  rwa [mean_mul,tilt_mean,mul_one] at h

lemma overlap_mono {H : ℝ} (hH : 0 ≤ H) : Monotone (overlap H) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (overlap_step hH n).1

lemma overlap_le_limit (H : ℝ) (n : ℕ) : overlap H n ≤ overlapLimit H :=
  le_ciSup (show BddAbove (Set.range (overlap H)) from
    ⟨H,by rintro a ⟨i,rfl⟩; exact overlap_bdd H i⟩) n

theorem overlap_converges {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (overlap H) atTop (𝓝 (overlapLimit H)) :=
  tendsto_atTop_ciSup (overlap_mono hH) ⟨H,by rintro a ⟨i,rfl⟩; exact overlap_bdd H i⟩

theorem overlap_stabilizes (hp : PairMoment) :
    ∃ q K : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ K ∧ ∀ H : ℝ, 0 ≤ H → ∀ n : ℕ,
      0 ≤ overlapLimit H - overlap H n ∧
      overlapLimit H - overlap H n ≤ K * √H * q^n := by
  obtain ⟨q,hq,hu,C,hC,hb⟩ := cross_fast hp
  let K := C / (1-q)
  have hK : 0 ≤ K := div_nonneg hC (sub_nonneg.mpr hu.le)
  have he : K * (1-q) = C := div_mul_cancel₀ C (by linarith)
  refine ⟨q,K,hq,hu,hK,fun H hH n => ⟨sub_nonneg.mpr (overlap_le_limit H n),?_⟩⟩
  have h : Antitone (fun j : ℕ => overlap H j + K*√H*q^j) := by
    apply antitone_nat_of_succ_le
    intro j
    have hh := (overlap_step hH j).2.trans (mul_le_mul_of_nonneg_left (hb j) (sqrt_nonneg H))
    rw [pow_succ]
    linarith [congrArg (fun r : ℝ => √H * (r*q^j)) he]
  rw [sub_le_iff_le_add']
  apply ciSup_le
  intro m
  exact ((overlap_mono hH (le_max_left m n)).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ K*√H*q^(max m n)))).trans
      (h (le_max_right m n))

end
end Energy
