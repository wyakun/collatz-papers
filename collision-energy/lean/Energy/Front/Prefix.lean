module

public import Energy.Projection.Fractional

@[expose] public section

/-! Keeping separate the powers of the individual prefix weights. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

open Overlap

def p : ℝ := 2/3

lemma pp : 0 < p := by norm_num [p]
lemma ph : 1/2 ≤ p := by norm_num [p]
lemma pu : p ≤ 1 := by norm_num [p]

lemma cube_p {y : ℝ} (hy : 0 ≤ y) : (y^p)^3 = y^2 := by
  rw [← rpow_mul_natCast hy,show p*((3:ℕ):ℝ)=2 by norm_num [p],rpow_two]

lemma cube_2p {y : ℝ} (hy : 0 ≤ y) : (y^(2*p))^3 = y^4 := by
  rw [← rpow_mul_natCast hy,show 2*p*((3:ℕ):ℝ)=↑(4:ℕ) by norm_num [p],rpow_natCast]

lemma small_rate : rate p < 1 := by
  have h1 : a p ≤ 2/5 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
    rw [a,cube_p (by norm_num)]
    norm_num
  have h2 : b p ≤ 7/4 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
    rw [b,cube_p (by norm_num)]
    norm_num
  rw [rate,div_lt_iff₀ (by linarith),one_mul]
  linarith

def prefixPower : ℕ → Row
  | 0 => fun _ => 1
  | n+1 => fun v => rate p * send (a p) n (prefixPower n) v

lemma prefix_level (n : ℕ) : Level n (prefixPower n) := by
  induction n with
  | zero => intro v;rfl
  | succ n ih => intro v; exact congrArg (rate p * ·) (send_level _ ih v)

lemma prefix_nn (n v : ℕ) : 0 ≤ prefixPower n v := by
  induction n generalizing v with
  | zero => exact zero_le_one
  | succ n ih =>
    exact mul_nonneg (rate_pos pp).le (send_nonneg (a_pos _).le (a_lt pp) n ih v)

lemma prefix_mean (n : ℕ) : rowMean n (prefixPower n) = rate p ^ n := by
  induction n with
  | zero => rw [prefixPower,mean_const,pow_zero]
  | succ n ih =>
    rw [prefixPower,mean_mul,mean_send (a_pos _).le (a_lt pp) (prefix_level _),ih,pow_succ']

lemma prefix_bound (n v : ℕ) : prefixPower n v ≤ rho n v ^ (2*p) := by
  change prefixPower n v ≤ ordinary p n v
  induction n generalizing v with
  | zero => simp [prefixPower,ordinary]
  | succ n ih =>
    exact (mul_le_mul_of_nonneg_left (send_mono (a_pos _).le (a_lt pp) n ih v)
      (rate_pos pp).le).trans (ordinary_envelope ph n v)

lemma prefix_step (n v : ℕ) :
    prefixPower (n+1) v =
      a p * prefixPower (n+1) (2*v) + b p * branch (prefixPower n) v := by
  rw [prefixPower]
  dsimp only
  rw [send_step (a_pos _).le (a_lt pp) (prefix_level n) v]
  linarith only [congrArg (· * branch (prefixPower n) v) (rate_eq pp)]

lemma exact_coarse (t l v : ℕ) :
    coarse (t+l) l (tilted p (t+l)) v ≤ rowMean t (tilted p t)*prefixPower l v := by
  induction l generalizing v with
  | zero => simp [prefixPower]
  | succ l ih =>
    rw [← Nat.add_assoc]
    apply (coarse_order _ _ (tilted_envelope pp pu _) v).trans
    rw [coarse_mul,coarse_send (a_pos p).le (a_lt pp) (Nat.le_add_left l t) (tilted_level _ _)]
    apply (mul_le_mul_of_nonneg_left (send_mono (a_pos p).le (a_lt pp) l ih v)
      (rate_pos pp).le).trans
    rw [send_mul,prefixPower,mul_left_comm]

end
end Energy.Front

/-! The equal-branch terms give exactly the previous prefix moment after averaging. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

open Overlap

def joint (n : ℕ) (v : ℕ) := prefixPower n v * rho n v ^ p
def product (n : ℕ) (v : ℕ) :=
  prefixPower n v * rho (n+1) (3*v+1)^p + prefixPower (n+1) (3*v+1) * rho n v ^ p

def psi (n : ℕ) := rowMean n (joint n)
def cost (n : ℕ) := rowMean n (product n)

lemma joint_level (n : ℕ) : Level n (joint n) := by
  intro v
  rw [joint,joint,prefix_level n v,rho_periodic n v]

lemma product_level (n : ℕ) : Level n (product n) := by
  intro v
  rw [product,product,show 3*(v+3^n)+1=3*v+1+3^(n+1) by ring,
    prefix_level n v,prefix_level (n+1) _,rho_periodic n v,rho_periodic (n+1) _]

lemma psi_nn (n : ℕ) : 0 ≤ psi n := mean_nonneg _ fun _ =>
  mul_nonneg (prefix_nn _ _) (rpow_nonneg (rho_nonneg _ _) _)

lemma aa : a p * (1/2:ℝ)^p = 1/4 := by
  rw [a,← mul_rpow (by norm_num) (by norm_num),p,
    show (1/4:ℝ)*(1/2) = (1/2)^3 by norm_num,← Real.rpow_natCast_mul (by norm_num),
    show ((3:ℕ):ℝ)*(2/3) = ↑(2:ℕ) by norm_num,rpow_natCast]
  norm_num

lemma bb : b p * (3/2:ℝ)^p = 9/4 := by
  rw [b,← mul_rpow (by norm_num) (by norm_num),p,
    show (9/4:ℝ)*(3/2) = (3/2)^3 by norm_num,← Real.rpow_natCast_mul (by norm_num),
    show ((3:ℕ):ℝ)*(2/3) = ↑(2:ℕ) by norm_num,rpow_natCast]
  norm_num

lemma joint_bound {X Y U V : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hu : 0 ≤ U) (hv : 0 ≤ V) :
    (a p * U + b p * V) * (1/2*X + 3/2*Y)^p ≤
      1/4 * (U * X^p) + 9/4 * (V * Y^p) + 9/4 * (V * X^p + U * Y^p) := by
  have ha := a_pos p
  have hb := b_pos p
  have h1 : a p * (3/2:ℝ)^p ≤ 9/4 :=
    (mul_le_mul_of_nonneg_right
      (rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 9/4) pp.le)
      (by positivity : 0 ≤ (3/2:ℝ)^p)).trans_eq bb
  have h2 : b p * (1/2:ℝ)^p ≤ 9/4 :=
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by norm_num) (by norm_num : (1:ℝ)/2 ≤ 3/2) pp.le) hb.le).trans_eq bb
  have h3 := rpow_add_le_add_rpow (by positivity : 0 ≤ (1/2:ℝ)*X)
    (by positivity : 0 ≤ (3/2:ℝ)*Y) pp.le pu
  rw [mul_rpow (by norm_num) hx,mul_rpow (by norm_num) hy] at h3
  apply (mul_le_mul_of_nonneg_left h3 (show 0 ≤ a p*U+b p*V by positivity)).trans
  linarith only [congrArg (· * (U*X^p)) aa,congrArg (· * (V*Y^p)) bb,
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ U*Y^p by positivity),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ V*X^p by positivity)]

lemma joint_step (n v : ℕ) : joint (n+1) v ≤
    1/4*joint (n+1) (2*v) + 9/4*branch (joint n) v + 9/4*branch (product n) v := by
  rw [joint,prefix_step,rho_step n v,show (3:ℝ)*(1-1/2)=3/2 by norm_num]
  unfold branch
  split
  next h =>
    have hh := joint_bound (rho_nonneg (n+1) (2*v)) (rho_nonneg n (pre v))
      (prefix_nn (n+1) (2*v)) (prefix_nn n (pre v))
    simpa only [product,joint,show 3*pre v+1 = 2*v by unfold pre;omega] using hh
  have hh := joint_bound (rho_nonneg (n+1) (2*v)) (le_refl 0)
      (prefix_nn (n+1) (2*v)) (le_refl 0)
  simpa only [joint,zero_rpow pp.ne',zero_mul,mul_zero,add_zero] using hh

theorem psi_step (n : ℕ) : psi (n+1) ≤ psi n + cost n := by
  have hu := mean_le (n+1) (joint_step n)
  rw [mean_add,mean_add,mean_mul,mean_double (joint_level (n+1)),mean_mul,
    mean_branch (joint_level _),mean_mul,mean_branch (product_level _)] at hu
  unfold psi cost
  linarith only [hu]

end
end Energy.Front
