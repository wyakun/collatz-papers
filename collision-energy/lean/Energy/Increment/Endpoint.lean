module

public import Energy.Increment.Precision

@[expose] public section

/-! Passage from the signed estimates to the Kolmogorov distance.
A supremum in the phase coordinate need not be attained. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real
noncomputable section

variable {p : ℕ → Row}

lemma uniform_lip (hm : Mixing) (hP : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ k u x y,
      |profileAt p k u x - profileAt p k u y| ≤ C * |x-y| := by
  obtain ⟨A,hA,ha⟩ := c₁_decay.bound
  obtain ⟨B,hB,hb⟩ := hermite_decay.bound
  obtain ⟨D,hD,hd⟩ := mean_bound hm hP
  refine ⟨A/2+B*D,by positivity,fun p hp k u x y => ?_⟩
  apply Gaussian.local_bound x y (f₁ := fun z => c₁ z/2 + (-hermite z)*phaseMean p k u)
  · intro z
    exact ((corr_deriv z).div_const 2).add ((pdf_deriv z).mul_const _)
  intro z _
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_neg]
  exact add_le_add (div_le_div_of_nonneg_right (ha z) (by norm_num))
    (mul_le_mul (hb z) (hd p hp k u) (abs_nonneg _) hB)

lemma eliminate_gap (hp : Family p) {s : ℝ} {k : ℕ} {t R D : ℝ} (ht : 0 < t) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (h : ∀ u z,
      t*(s*profileAt p k u z) ≤ R + D*spreadAt p k s u) :
    t*sidePeak p k s ≤ R := by
  rw [mul_comm,← le_div_iff₀ ht]
  apply sidePeak_le (div_nonneg hR ht.le)
  intro u z
  have hz := pdf_pos z
  have hc : 0 < t*pdf z+D := by positivity
  have he : extremum p k s ≤ (R+D*extremum p k s-t*(s*(corr z/2))) / (t*pdf z+D) := by
    apply extremum_le
    intro v
    rw [le_div_iff₀ hc]
    have hh := h v z
    unfold profileAt lead spreadAt at hh
    linarith only [hh]
  rw [le_div_iff₀ hc] at he
  have hl := mul_le_mul_of_nonneg_left (extremum_ge hp k s u)
    (mul_pos ht hz).le
  rw [le_div_iff₀ ht,profileAt,lead]
  linarith only [he,hl]

lemma bound_upper (hm : Mixing) (hP : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ s : ℝ, |s| = 1 → ∀ n k : ℕ, 0 < n → k ≤ n → short (n+k) k →
      directed (n+k) (mixed p k n) s ≤ unit (n+k)*sidePeak p k s + C*unit (n+k)^2 := by
  obtain ⟨A,hA,ha⟩ := precise hm hP
  refine ⟨A,hA,fun p hp s hs n k hn hk hl => ?_⟩
  have ht := unit_pos (show 0 < n+k by omega)
  apply directed_le (add_nonneg (mul_nonneg ht.le (sidePeak_bounds hp k hs 0 0).1)
    (mul_nonneg hA (sq_nonneg _)))
  intro w
  let x := loc (n+k) w
  let u := x-((n+k:ℕ):ℝ)/2
  let y := unit (n+k)*x
  have h := ha p hp n k hn hk hl s x u y hs rfl rfl
  rw [show position (n+k) x = w from position_loc _ _] at h
  have hh := (signed_le hs _).trans h
  unfold profileAt lead spreadAt at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (side_extremum hp k hs y) ht.le]

lemma bound_lower (hm : Mixing) (hP : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ s : ℝ, |s| = 1 → ∀ n k : ℕ, 0 < n → k ≤ n → short (n+k) k →
      unit (n+k)*sidePeak p k s ≤ directed (n+k) (mixed p k n) s + C*unit (n+k)^2 := by
  obtain ⟨A,hA,ha⟩ := precise hm hP
  obtain ⟨B,hB,hb⟩ := uniform_lip hm hP
  obtain ⟨D,hD,hd⟩ := pdf_decay.bound
  refine ⟨A+2*B,by positivity,fun p hp s hs n k hn hk hl => ?_⟩
  have hm' : 0 < n+k := by omega
  have ht := unit_pos hm'
  apply eliminate_gap hp ht (mul_nonneg ht.le hD)
    (add_nonneg (directed_bounds (mixed_interval hp k n) hs 0).1
      (mul_nonneg (by positivity) (sq_nonneg _)))
  intro u z
  obtain ⟨x,hx,he⟩ := match_mean (p := p) hm' k u z
  let y := unit (n+k)*x
  have hv := ha p hp n k hn hk hl s x _ y hs rfl rfl
  have hmean : profileAt p k (x-((n+k:ℕ):ℝ)/2) y = profileAt p k u y := by
    rw [profileAt,he,profileAt]
  have hspread : spreadAt p k s (x-((n+k:ℕ):ℝ)/2) = spreadAt p k s u := by
    rw [spreadAt,he,spreadAt]
  rw [hmean,hspread,abs_sub_comm] at hv
  have h1 := (signed_le hs _).trans hv
  have h2 := (directed_bounds (m := n+k) (mixed_interval hp k n) hs (position (n+k) x)).2
  have h3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hd y))
    (mul_nonneg ht.le (spread_nn hp k s u))
  have h4 := (hb p hp k u z y).trans (mul_le_mul_of_nonneg_left
    (by rw [abs_sub_comm];exact hx : |z-y| ≤ 2*unit (n+k)) hB)
  have h5 := mul_le_mul_of_nonneg_left ((signed_le hs _).trans h4) ht.le
  linarith only [h1,h2,h3,h5]

lemma precise_distance (hm : Mixing) (hP : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ s : ℝ, |s| = 1 → ∀ n k : ℕ, 0 < n → k ≤ n → short (n+k) k →
      |directed (n+k) (mixed p k n) s - unit (n+k)*sidePeak p k s| ≤ C/((n+k:ℕ):ℝ) := by
  obtain ⟨A,hA,ha⟩ := bound_upper hm hP
  obtain ⟨B,hB,hb⟩ := bound_lower hm hP
  refine ⟨A+B,by positivity,fun p hp s hs n k hn hk hlen => ?_⟩
  rw [div_eq_mul_inv,← unit_sq]
  have h0 := sq_nonneg (unit (n+k))
  exact abs_le.mpr ⟨by linarith only [hb p hp s hs n k hn hk hlen,mul_nonneg hA h0],
    by linarith only [ha p hp s hs n k hn hk hlen,mul_nonneg hB h0]⟩

end
end Energy.Increment.Grid
