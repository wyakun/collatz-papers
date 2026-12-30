module

public import Energy.Increment.Recenter
public import Energy.Increment.Discrepancy

@[expose] public section

/-! Expansion with uniform error at a starting depth of order at most
the sixth root. The phase is retained until after averaging. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real
noncomputable section

def short (m k : ℕ) : Prop := scale k^3*unit m ≤ 8
def cube := 8*(rangeSlope+3)^3

lemma cube_pos : 0 < cube := by unfold cube;have h := rangeSlope_pos;positivity

lemma box_cube {m k : ℕ} (h : short m k) : boxSize k^3*unit m ≤ cube := by
  unfold boxSize cube
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (show scale k^3*unit m ≤ 8 from h)
    (show 0 ≤ (rangeSlope+3)^3 by have h' := rangeSlope_pos;positivity)]

lemma cell_expansion : ∃ C : ℝ, 0 ≤ C ∧ ∀ n k : ℕ, 0 < n → k ≤ n → short (n+k) k → ∀ v x,
    |clock n (x-value k v) - secondJet (unit (n+k)) k (unit (n+k)*x)
      (phaseSum k (x-((n+k:ℕ):ℝ)/2) (value k v))| ≤ C/((n+k:ℕ):ℝ) := by
  obtain ⟨A,hA,ha⟩ := clock_round
  obtain ⟨B,hB,hb⟩ := rebase
  have hg := rangeSlope_pos
  have ht := cube_pos
  refine ⟨2*A+B*cube,by positivity,fun n k hn hk hs v x => ?_⟩
  let g := phaseSum k (x-((n+k:ℕ):ℝ)/2) (value k v)
  have h1 : |clock n (x-value k v) - prediction n (x-g)| ≤ 2*A/((n+k:ℕ):ℝ) := by
    have he : x-g = x-value k v-phase (x-value k v-n/2) := by
      unfold g phaseSum
      rw [Nat.cast_add,show x-((n:ℝ)+k)/2+(k/2-value k v) = x-value k v-n/2 by ring]
      ring
    rw [he]
    apply (ha _ hn _).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk : (k:ℝ) ≤ n) hA]
  have hR : scale k ≤ boxSize k := le_mul_of_one_le_left (scale_pos _).le (by linarith)
  have h2 := hb n k hn hk x g _ ((scale_one k).trans hR)
    ((by unfold scale;linarith : (k:ℝ) ≤ scale k).trans hR)
    (by simpa [g] using stair_box (k := k) (x-((n+k:ℕ):ℝ)/2) (v := v) le_rfl zero_le_one)
  apply ((abs_sub_le _ _ _).trans (add_le_add h1 h2)).trans
  rw [add_div]
  apply add_le_add le_rfl
  rw [div_eq_mul_inv,← unit_sq]
  linarith only [mul_le_mul_of_nonneg_left (box_cube hs)
    (show 0 ≤ B*unit (n+k)^2 by positivity)]

def quadraticResponse (p : ℕ → Row) (k : ℕ) (u y : ℝ) :=
  (hermite y*secondBias p k u - c₁ y*phaseMean p k u)/2

lemma profile_integral {p : ℕ → Row} (hp : Family p) (k : ℕ) (u z : ℝ) :
    integrate p k (fun v => lead (phaseSum k u (value k v)) z) = profileAt p k u z := by
  unfold lead profileAt
  simp only [add,mul,const hp,phaseMean,lead]

lemma second_integral {p : ℕ → Row} (hp : Family p) (k : ℕ) (u y t : ℝ) :
    integrate p k (fun v => secondJet t k y (phaseSum k u (value k v))) =
      upper y + t*profileAt p k u y + t^2*quadraticResponse p k u y := by
  unfold secondJet quadraticResponse secondBias secondAt phaseMean
  rw [add,add,mul,profile_integral hp,const hp,mul,sub,mul,mul,sub,const hp]
  ring

theorem second_expansion : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ n k : ℕ, 0 < n → k ≤ n →
    short (n+k) k → ∀ x u y, u = x-((n+k:ℕ):ℝ)/2 → y = unit (n+k)*x →
      |mixed p k n (position (n+k) x) - upper (coord (n+k) (position (n+k) x)) -
        unit (n+k)*profileAt p k u y - unit (n+k)^2*quadraticResponse p k u y| ≤
        C*unit (n+k)^2 := by
  obtain ⟨A,hA,ha⟩ := cell_expansion
  refine ⟨A,hA,fun p hp n k hn hk hs x u y hu hy => ?_⟩
  subst u y
  have h := int_error hp k (fun v => ha n k hn hk hs v x)
  rw [second_integral hp,← sub_sub,← sub_sub,div_eq_mul_inv A,← unit_sq] at h
  rw [center_mixed,coord_position]
  exact h

theorem response_bound (hm : Mixing) (hP : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ k s u y, |s| = 1 →
      |quadraticResponse p k u y| ≤ C + |y| * pdf y * boxSize k * spreadAt p k s u := by
  obtain ⟨A,hA,ha⟩ := second_near_extremum hm hP
  obtain ⟨B,hB,hb⟩ := mean_bound hm hP
  obtain ⟨D,hD,hd⟩ := hermite_decay.bound
  obtain ⟨E,hE,he⟩ := c₁_decay.bound
  refine ⟨(D*A+E*B)/2,by positivity,fun p hp k s u y hs => ?_⟩
  have h0 : |hermite y| = |y| * pdf y := by rw [hermite,abs_mul,abs_of_pos (pdf_pos y)]
  have h1 := mul_le_mul_of_nonneg_left (ha p hp k s u hs) (abs_nonneg (hermite y))
  have h2 := mul_le_mul (he y) (hb p hp k u) (abs_nonneg _) hE
  have h3 := mul_le_mul_of_nonneg_right (hd y) hA
  rw [quadraticResponse,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀
    (by norm_num : (0:ℝ)<2),← h0]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [h1,h2,h3]

lemma spend_spread : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ m k s u y, 0 < m →
    short m k → |s| = 1 →
    unit m^2*(|y| * pdf y * boxSize k * spreadAt p k s u) ≤
      C * unit m^2 + unit m * pdf y * spreadAt p k s u := by
  obtain ⟨D,hD,hd⟩ := pdf_decay 2
  have hc := cube_pos
  refine ⟨2*cube*D,by positivity,fun p hp m k s u y hm hk hs => ?_⟩
  have h := unit_pos hm
  have hg := pdf_pos y
  have hb := boxSize_pos k
  have hu := spread_nn hp k s u
  have h1 : unit m * |y| * boxSize k ≤ 1 + unit m^2*y^2*boxSize k^2 := by
    have hh : ∀ x : ℝ, x ≤ 1+x^2 := fun x => by nlinarith [sq_nonneg (x-1)]
    simpa only [mul_pow,sq_abs] using hh (unit m*|y| *boxSize k)
  have h2 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ unit m*pdf y*spreadAt p k s u by positivity)
  have h3 := mul_le_mul_of_nonneg_left (spread_bound hp k hs u)
    (show 0 ≤ unit m^3*pdf y*y^2*boxSize k^2 by positivity)
  have h4 := mul_le_mul (box_cube hk) ((le_abs_self _).trans (hd y))
    (show 0 ≤ y^2*pdf y by positivity) hc.le
  linarith only [h2,h3,mul_le_mul_of_nonneg_left h4 (sq_nonneg (unit m))]

theorem precise (hm : Mixing) (hP : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → ∀ n k : ℕ, 0 < n → k ≤ n → short (n+k) k →
    ∀ s x u y, |s| = 1 → u = x-((n+k:ℕ):ℝ)/2 → y = unit (n+k)*x →
    |mixed p k n (position (n+k) x) - upper (coord (n+k) (position (n+k) x)) -
        unit (n+k)*profileAt p k u y| ≤
      C*unit (n+k)^2 + unit (n+k)*pdf y * spreadAt p k s u := by
  obtain ⟨A,hA,ha⟩ := second_expansion
  obtain ⟨B,hB,hb⟩ := response_bound hm hP
  obtain ⟨D,hD,hd⟩ := spend_spread
  refine ⟨A+B+D,by positivity,fun p hp n k hn hk hs s x u y h0 hu hy => ?_⟩
  have h1 := abs_le.mp (ha p hp n k hn hk hs x u y hu hy)
  have h2 := abs_le.mp (hb p hp k s u y h0)
  have h3 := hd p hp (n+k) k s u y (by omega) hs h0
  have ht := sq_nonneg (unit (n+k))
  apply abs_le.mpr
  constructor <;> linarith only [h1,mul_le_mul_of_nonneg_left h2.1 ht,
    mul_le_mul_of_nonneg_left h2.2 ht,h3]

end
end Energy.Increment.Grid
