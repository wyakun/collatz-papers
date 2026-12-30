module

public import Energy.Front.Prefix
public import Energy.Projection.Deficit

@[expose] public section

/-! A mixed bound for the cross terms with exponents 4/3 and 2/3. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

open Overlap

-- Cube the inequality separately when x*y is at least R^3,
-- when y is at most R^9, and when x is at most R^(-6).
lemma mixed_cut {x y z R δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z ≤ x^(2*p)) (hr : 1 ≤ R) (hd : 0 < δ) :
    z*y^p ≤ R^6*z + 1/R^2 + (1/(R^δ)^2)*(x^2 + (x*y)^(1+δ)) := by
  have hR := zero_lt_one.trans_le hr
  have hxy := mul_nonneg hx hy
  have ht : (z*y^p)^3 ≤ x^2*(x*y)^2 := by
    rw [mul_pow,cube_p hy]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz h 3) (sq_nonneg y)).trans_eq
    rw [cube_2p hx]
    ring
  rcases le_or_gt (R^3) (x*y) with hu|hu
  · apply le_add_of_nonneg_of_le (by positivity)
    have hh := power_cut hxy (one_le_pow₀ hr) hd hu
    rw [← Real.rpow_natCast_mul hR.le, mul_comm (↑(3:ℕ):ℝ) δ,
      Real.rpow_mul_natCast hR.le] at hh
    let b := (x*y)^(1+δ)
    have hb : 0 ≤ b := by unfold b;positivity
    have he : x^2*b^2 ≤ (x^2+b)^3 := by
      have hp : x^2 ≤ x^2+b := le_add_of_nonneg_right hb
      have hp' : b ≤ x^2+b := le_add_of_nonneg_left (sq_nonneg x)
      rw [show (x^2+b)^3 = (x^2+b)*(x^2+b)^2 by ring]
      exact mul_le_mul hp (pow_le_pow_left₀ hb hp' 2) (sq_nonneg b) (by positivity)
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    refine ht.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxy hh 2)
      (sq_nonneg x)).trans ?_)
    change x^2*((1/(R^δ)^3)*b)^2 ≤ ((1/(R^δ)^2)*(x^2+b))^3
    field_simp
    exact he
  apply le_add_of_le_of_nonneg _ (by positivity)
  rcases le_or_gt y (R^9) with hw|hw
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm (R^6)]
    apply mul_le_mul_of_nonneg_left _ hz
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [cube_p hy]
    exact (pow_le_pow_left₀ hy hw 2).trans_eq (by ring)
  apply le_add_of_nonneg_of_le (by positivity)
  have hs : x ≤ 1/R^6 := by
    apply le_of_mul_le_mul_right _ (pow_pos hR 9)
    exact ((mul_le_mul_of_nonneg_left hw.le hx).trans hu.le).trans_eq (by field_simp)
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  exact ht.trans ((mul_le_mul (pow_le_pow_left₀ hx hs 2)
    (pow_le_pow_left₀ hxy hu.le 2) (sq_nonneg _) (sq_nonneg _)).trans_eq (by field_simp))

lemma base_choice : ∃ b : ℝ, 1 < b ∧ b^6 * rate p < 1 := by
  have h : Continuous (fun b : ℝ => b^6 * rate p) := by fun_prop
  have h1 : (1:ℝ)^6 * rate p < 1 := by simpa using small_rate
  have he : ∀ᶠ b : ℝ in 𝓝[>] 1, b^6 * rate p < 1 :=
    ((h.tendsto 1).mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds h1)
  have hh : ∀ᶠ b : ℝ in 𝓝[>] 1, 1 < b := self_mem_nhdsWithin
  exact (hh.and he).exists

end
end Energy.Front

/-! The cross terms are summable, giving a uniform prefix bound. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

open Overlap

lemma cost_bound {R δ B : ℝ} (hr : 1 ≤ R) (hd : 0 < δ) (n : ℕ)
    (hb : rowMean n (fun v => pair n v ^ (1+δ)) ≤ B) :
    cost n ≤ R^6 * (4*rate p^n) + 2*(1/R^2) +
      (1/(R^δ)^2)*(collision n + 3*collision (n+1) + 2*B) := by
  have hR := zero_lt_one.trans_le hr
  have ht (v : ℕ) : product n v ≤
      R^6*(prefixPower n v + prefixPower (n+1) (3*v+1)) + 2*(1/R^2) +
      (1/(R^δ)^2)*(rho n v ^2 + rho (n+1) (3*v+1)^2 + 2*pair n v ^ (1+δ)) := by
    have h1 := mixed_cut (rho_nonneg n v) (rho_nonneg (n+1) (3*v+1))
      (prefix_nn n v) (prefix_bound n v) hr hd
    have h2 := mixed_cut (rho_nonneg (n+1) (3*v+1)) (rho_nonneg n v)
      (prefix_nn (n+1) (3*v+1)) (prefix_bound (n+1) (3*v+1)) hr hd
    rw [mul_comm (rho (n+1) (3*v+1)) (rho n v)] at h2
    unfold product pair
    linarith only [h1,h2]
  apply (mean_le _ ht).trans
  rw [mean_add,mean_add,mean_mul,mean_add,prefix_mean,mean_const,mean_mul,mean_add,
      mean_add,mean_mul]
  have h1 := mean_odd (prefixPower (n+1)) n (prefix_nn _)
  rw [prefix_mean,pow_succ] at h1
  have h2 : rate p^n*rate p ≤ rate p^n :=
    mul_le_of_le_one_right (pow_nonneg (rate_pos pp).le _) small_rate.le
  have h3 := mean_odd (fun i => rho (n+1) i ^ 2) n (fun _ => sq_nonneg _)
  unfold collision
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (by linarith only [h1,h2]) (by positivity)) le_rfl)
    (mul_le_mul_of_nonneg_left (by linarith only [h3,hb]) (by positivity))

theorem cost_fast (hm : Mixing) (hp : PairMoment) : Fast cost := by
  obtain ⟨A,hA,ha⟩ := scalar_uniform hm hp
  have hD := slope_pos hm hp
  obtain ⟨δ,hd,B,hB,hb⟩ := hp
  obtain ⟨r,hr,hh⟩ := base_choice
  have hr0 := zero_lt_one.trans hr
  have h1 := one_lt_rpow hr hd
  have hq := rate_pos pp
  have hx := Fast.geom (show 0 < r^6 * rate p by positivity) hh
  have hy := Fast.geom (show 0 < 1/r^2 by positivity)
    ((div_lt_one (by positivity)).mpr (one_lt_pow₀ hr (by norm_num)))
  have hz := Fast.geom (show 0 < 1/(r^δ)^2 by positivity)
    ((div_lt_one (by positivity)).mpr (one_lt_pow₀ h1 (by norm_num)))
  apply (((hx.const_mul (show (0:ℝ) ≤ 4 by norm_num)).add
    (hy.const_mul (show (0:ℝ) ≤ 2 by norm_num))).add
    ((hz.linear.const_mul (show 0 ≤ 4*slope by positivity)).add
      (hz.const_mul (show 0 ≤ 3*slope+4*A+2*B by positivity)))).of_le
  intro n
  apply (cost_bound (one_le_pow₀ hr.le (n := n)) hd n (hb n)).trans
  have he : collision n + 3*collision (n+1) + 2*B ≤
      4*slope*n + (3*slope+4*A+2*B) := by
    have ht := (abs_le.mp (ha (n+1))).2
    rw [Nat.cast_succ] at ht
    linarith only [ht,(abs_le.mp (ha n)).2]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 1/((r^n)^δ)^2 by positivity))).trans_eq
  rw [← Real.rpow_natCast_mul hr0.le,mul_comm (n:ℝ) δ,Real.rpow_mul_natCast hr0.le,
    mul_pow,one_div_pow,one_div_pow,pow_right_comm r n 6,pow_right_comm r n 2,
    pow_right_comm (r^δ) n 2]
  ring

theorem psi_bound (hm : Mixing) (hp : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, psi l ≤ C := by
  obtain ⟨q,hq,hu,C,hC,hc⟩ := cost_fast hm hp
  refine ⟨psi 0 + C * (1-q)⁻¹,add_nonneg (psi_nn _) (mul_nonneg hC
    (inv_nonneg.mpr (sub_nonneg.mpr hu.le))),fun l => ?_⟩
  have ht := (hasSum_geometric_of_lt_one hq.le hu).mul_left C
  have hh := sum_le_sum (s := range l) fun i _ =>
    (show psi (i+1) - psi i ≤ C*q^i by linarith only [psi_step i,hc i])
  rw [sum_range_sub] at hh
  have he := (ht.summable.sum_le_tsum (range l) (fun i _ => by positivity)).trans_eq ht.tsum_eq
  linarith only [hh,he]

end
end Energy.Front
