module

public import Energy.Increment.Endpoint

@[expose] public section

/-! The extrema over all phases reduce to two finite lists. For a
strict cut the left limit must also be considered when several cells
have coincident phases. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real Finset
noncomputable section

lemma phase_decompose (x : ℝ) : ∃ j : ℤ, x = phase x + 3/2*j := by
  refine ⟨⌊x/(3/2)⌋,?_⟩
  unfold phase Int.fract
  ring

lemma phase_small {x : ℝ} (hl : 0 ≤ x) (hu : x < 3/2) : phase x = x := by
  have he := Int.fract_eq_self.mpr (show 0 ≤ x/(3/2) ∧ x/(3/2) < 1 from
    ⟨by positivity,by linarith⟩)
  rw [phase,he]
  ring

lemma phase_difference {x y : ℝ} (h : phase y ≤ phase x) :
    phase (x-y) = phase x - phase y := by
  obtain ⟨i,hi⟩ := phase_decompose x
  obtain ⟨j,hj⟩ := phase_decompose y
  have he : x-y = phase x - phase y + 3/2*((i-j:ℤ):ℝ) := by push_cast; linarith
  rw [he,phase_translate]
  exact phase_small (sub_nonneg.mpr h) (by linarith [(phase_bounds y).1,(phase_bounds x).2])

lemma left_cost (x : ℝ) {δ : ℝ} (hd : 0 < δ) :
    3/2 ≤ phase (-x)+phase (x-δ)+δ := by
  obtain ⟨i,hi⟩ := phase_decompose (-x)
  obtain ⟨j,hj⟩ := phase_decompose (x-δ)
  have hp : (0:ℝ) < ((-i-j:ℤ):ℝ) := by
    push_cast
    linarith [(phase_bounds (-x)).1,(phase_bounds (x-δ)).1]
  have he : (1:ℝ) ≤ ((-i-j:ℤ):ℝ) := by
    have h : (0:ℤ) < -i-j := by exact_mod_cast hp
    exact_mod_cast (show (1:ℤ) ≤ -i-j by omega)
  push_cast at he
  linarith

def fromRight (p : ℕ → Row) (k i : ℕ) :=
  phaseMean p k (value k i - (k:ℝ)/2)

def fromLeft (p : ℕ → Row) (k i : ℕ) :=
  integrate p k (fun v => value k v+3/2-phase (value k v-value k i))

variable {p : ℕ → Row}

lemma positive_cells (hp : Family p) (k : ℕ) :
    ((range (3^k)).filter fun i => 0 < p k i).Nonempty := by
  by_contra h
  have hz : ∑ i ∈ range (3^k), p k i = 0 := by
    apply sum_eq_zero
    intro i hi
    exact le_antisymm (le_of_not_gt (fun hpos => h ⟨i, mem_filter.mpr ⟨hi,hpos⟩⟩))
      (mass_nn hp k i)
  have h1 := mass_one hp k
  simp [rowMean,hz] at h1

lemma finite_le (hp : Family p) {k : ℕ} {f g : Row}
    (h : ∀ v ∈ (range (3^k)).filter (fun i => 0 < p k i), f v ≤ g v) :
    integrate p k f ≤ integrate p k g := by
  unfold integrate rowMean
  refine div_le_div_of_nonneg_right (sum_le_sum fun i hi => ?_) (by positivity)
  rcases (mass_nn hp k i).eq_or_lt with hz|hpos
  · simp only [← hz, zero_mul, le_refl]
  exact mul_le_mul_of_nonneg_left (h i (mem_filter.mpr ⟨hi,hpos⟩)) hpos.le

lemma fromLeft_le (hp : Family p) (k i : ℕ) :
    fromLeft p k i ≤ extremum p k 1 := by
  by_contra! h
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (sub_pos.mpr h)
  let u := value k i - (k:ℝ)/2 - δ
  have h1 : fromLeft p k i ≤ phaseMean p k u + δ := by
    rw [phaseMean,← const hp k δ,← add]
    apply mono hp
    intro v
    have he : u+((k:ℝ)/2-value k v) = value k i-value k v-δ := by unfold u;ring
    rw [phaseSum,he]
    have ht := left_cost (value k i-value k v) hδ
    rw [neg_sub] at ht
    linarith
  linarith [extremum_ge hp k 1 u]

lemma fromRight_ge (hp : Family p) (k i : ℕ) :
    -extremum p k (-1) ≤ fromRight p k i := by
  unfold fromRight
  linarith [extremum_ge hp k (-1) (value k i - (k:ℝ)/2)]

lemma bracket_by_cells (hp : Family p) (k : ℕ) (u : ℝ) :
    ∃ i ∈ (range (3^k)).filter (fun v => 0 < p k v),
    ∃ j ∈ (range (3^k)).filter (fun v => 0 < p k v),
      fromRight p k j ≤ phaseMean p k u ∧ phaseMean p k u ≤ fromLeft p k i := by
  let q (v : ℕ) := u+((k:ℝ)/2-value k v)
  have hn := positive_cells hp k
  obtain ⟨i,hi,hu⟩ := exists_max_image _ (fun v => phase (q v)) hn
  obtain ⟨j,hj,hl⟩ := exists_min_image _ (fun v => phase (q v)) hn
  refine ⟨i,hi,j,hj,finite_le hp (fun v hv => ?_),finite_le hp (fun v hv => ?_)⟩
  · have he : value k j - (k:ℝ)/2 + ((k:ℝ)/2 - value k v) = q v - q j := by
      unfold q;ring
    rw [phaseSum,phaseSum,he,phase_difference (hl v hv)]
    exact add_le_add le_rfl (sub_le_self _ (phase_bounds _).1)
  have he : value k v - value k i = q i - q v := by unfold q;ring
  rw [phaseSum,he,phase_difference (hu v hv)]
  change value k v + phase (q v) ≤ _
  linarith [(phase_bounds (q i)).2]

theorem finite_extrema (hp : Family p) (k : ℕ) :
    ∃ i < 3^k, ∃ j < 3^k, 0 < p k i ∧ 0 < p k j ∧
      extremum p k 1 = fromLeft p k i ∧
      -extremum p k (-1) = fromRight p k j := by
  have hn := positive_cells hp k
  obtain ⟨i,hi,hu⟩ := exists_max_image _ (fromLeft p k) hn
  obtain ⟨j,hj,hl⟩ := exists_min_image _ (fromRight p k) hn
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  refine ⟨i,mem_range.mp hi,j,mem_range.mp hj,hi',hj',le_antisymm ?_ (fromLeft_le hp k i),
    le_antisymm (fromRight_ge hp k j) ?_⟩
  · apply extremum_le
    intro u
    obtain ⟨v,hv,_,_,_,h⟩ := bracket_by_cells hp k u
    rw [one_mul]
    exact h.trans (hu v hv)
  rw [le_neg]
  apply extremum_le
  intro u
  obtain ⟨_,_,v,hv,h,_⟩ := bracket_by_cells hp k u
  rw [neg_one_mul]
  exact neg_le_neg ((hl v hv).trans h)

end
end Energy.Increment.Grid
