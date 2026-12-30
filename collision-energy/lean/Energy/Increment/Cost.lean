module

public import Energy.Increment.Concentration

@[expose] public section

/-! Cost of replacing a sum of two branch heights by either summand.
The constants are uniform in the number d of unobserved levels. -/

namespace Energy.Increment
open Real
noncomputable section

def loss (d m v : ℕ) := min (weight d m v) (pair m v) +
    min (weight d (m+1) (3*v+1)) (pair m v)

def fee (m : ℕ) := ⨆ d, rowMean m (loss d m)

lemma pair_nn (m v : ℕ) : 0 ≤ pair m v :=
  mul_nonneg (rho_nonneg _ _) (rho_nonneg _ _)

lemma loss_nn (d m v : ℕ) : 0 ≤ loss d m v :=
  add_nonneg (le_min (weight_nn _ _ _) (pair_nn _ _)) (le_min (weight_nn _ _ _) (pair_nn _ _))

lemma loss_level (d m : ℕ) : Level m (loss d m) := by
  intro v
  unfold loss
  rw [weight_level d m v,pair_level m v,show 3*(v+3^m)+1 = 3*v+1+3^(m+1) by ring,
    weight_level d (m+1) (3*v+1)]

lemma loss_le (d m : ℕ) : rowMean m (loss d m) ≤ fee m := by
  have h : BddAbove (Set.range (fun i => rowMean m (loss i m))) := by
    refine ⟨rowMean m (fun v => pair m v + pair m v),?_⟩
    rintro _ ⟨i,rfl⟩
    exact mean_le _ fun _ => add_le_add (min_le_right _ _) (min_le_right _ _)
  exact le_ciSup h d

lemma fee_nn (m : ℕ) : 0 ≤ fee m := (mean_nonneg _ (loss_nn 0 m)).trans (loss_le 0 m)

lemma meet_cut {x y R δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hR : 1 ≤ R) (hd : 0 < δ) :
    min x y ≤ R * min 1 x + (1/R^δ)*y^(1+δ) := by
  have h := zero_lt_one.trans_le hR
  rcases le_total R y with h₁|h₁
  · exact le_add_of_nonneg_of_le (mul_nonneg h.le (le_min zero_le_one hx))
      ((min_le_right _ _).trans (power_cut hy hR hd h₁))
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [mul_min_of_nonneg _ _ h.le,mul_one]
  exact le_min ((min_le_right _ _).trans h₁)
    ((min_le_left _ _).trans (le_mul_of_one_le_left hx hR))

theorem fee_bound (hm : Mixing) (hp : PairMoment) {K : ℝ} (hK : Uniform K)
    {R δ B : ℝ} (hR : 1 ≤ R) (hd : 0 < δ) (m : ℕ)
    (hB : rowMean m (fun v => pair m v ^ (1+δ)) ≤ B) :
    fee m ≤ R * (small K m + 3*small K (m+1)) + 2*(1/R^δ)*B := by
  have h0 := zero_lt_one.trans_le hR
  apply ciSup_le
  intro d
  let f (n v : ℕ) := min 1 (weight d n v)
  have h (v : ℕ) : loss d m v ≤ R*(f m v + f (m+1) (3*v+1)) +
      2*(1/R^δ)*(pair m v)^(1+δ) := by
    unfold loss f
    linarith [meet_cut (weight_nn d m v) (pair_nn m v) hR hd,
      meet_cut (weight_nn d (m+1) (3*v+1)) (pair_nn m v) hR hd]
  refine (mean_le m h).trans ?_
  rw [mean_add,mean_mul,mean_add,mean_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hB (by positivity))
  apply mul_le_mul_of_nonneg_left _ h0.le
  apply add_le_add (concentrated hm hp hK d m)
  exact (mean_odd (f (m+1)) m (fun v => le_min zero_le_one (weight_nn _ _ _))).trans
    (mul_le_mul_of_nonneg_left (concentrated hm hp hK d (m+1)) (by norm_num))

theorem fee_rapid (hm : Mixing) (hp : PairMoment) : Rapid fee := by
  obtain ⟨K,hK⟩ := uniform hm hp
  have hp' := hp
  obtain ⟨δ,hd,B,hB,hbound⟩ := hp'
  intro k
  obtain ⟨l,hl⟩ := exists_nat_gt (k/δ : ℝ)
  have hδ : (k:ℝ) ≤ l * δ := (div_lt_iff₀ hd).mp hl |>.le
  have h0 := small_rapid hm hp K
  have hs : Rapid (fun n => small K n + 3*small K (n+1)) :=
    h0.add ((h0.shift 1).mul_left 3)
  obtain ⟨A,hA,ha⟩ := hs (k+l)
  refine ⟨A+2*B,by positivity,fun n => ?_⟩
  have hn := scale_pos n
  have hR : 1 ≤ scale n ^ l := one_le_pow₀ (scale_one n)
  have hv : scale n ^ k ≤ (scale n ^ l) ^ δ := by
    rw [← rpow_natCast_mul hn.le,← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (scale_one n) hδ
  rw [abs_of_nonneg (fee_nn n)]
  apply (mul_le_mul_of_nonneg_right (fee_bound hm hp hK hR hd n (hbound n)) (by positivity)).trans
  rw [add_mul]
  apply add_le_add
  · apply le_trans _ (ha n)
    rw [pow_add]
    exact (by ring : scale n ^ l * (small K n + 3*small K (n+1)) * scale n ^ k =
      (small K n + 3*small K (n+1)) * (scale n ^ k * scale n ^ l)).le.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*(1/(scale n ^ l)^δ)*B)).trans
  exact le_of_eq (by field_simp)

end
end Energy.Increment
