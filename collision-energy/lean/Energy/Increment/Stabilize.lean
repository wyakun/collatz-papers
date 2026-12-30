module

public import Energy.Increment.Extrema

@[expose] public section

/-! Absolute convergence of the finite-level coefficients and rapid
convergence to the tilted coefficient as the extra depth grows. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real Finset Filter Topology
noncomputable section

def jump (p : ℕ → Row) (k : ℕ) := peak p (k+1) - peak p k

def limitPeak (p : ℕ → Row) := peak p 0 + ∑' k, jump p k

def sideJump (p : ℕ → Row) (s : ℝ) (k : ℕ) := sidePeak p (k+1) s - sidePeak p k s

def sideLimit (p : ℕ → Row) (s : ℝ) := sidePeak p 0 s + ∑' k, sideJump p s k

lemma rapid_series {e : ℕ → ℝ} (he : Rapid e) {a b : ℕ → ℝ}
    (hb : ∀ k, b k = a (k+1) - a k) (h : ∀ k, |b k| ≤ e k) :
    Summable b ∧ ∀ k, |a k - (a 0 + ∑' i, b i)| ≤ tail e k := by
  have hs : Summable b := he.summable.of_norm_bounded (f := b)
    (fun k => by rw [Real.norm_eq_abs]; exact h k)
  refine ⟨hs,fun k => ?_⟩
  have hu := hs.sum_add_tsum_nat_add k
  rw [show (∑ i ∈ range k, b i) = a k - a 0 by
    simp only [hb];rw [sum_range_sub]] at hu
  rw [show a k - (a 0 + ∑' i, b i) = -(∑' i, b (i+k)) by linarith,abs_neg]
  have ha := norm_tsum_le_tsum_norm (f := fun i => b (i+k))
    (by simpa only [Real.norm_eq_abs] using (summable_nat_add_iff k).mpr hs.abs)
  simp only [Real.norm_eq_abs] at ha
  exact ha.trans (((summable_nat_add_iff k).mpr hs.abs).tsum_le_tsum
    (fun i => (h (i+k)).trans (le_abs_self _)) ((summable_nat_add_iff k).mpr he.summable.abs))

theorem side_stabilizes (hm : Mixing) (hP : PairMoment) :
    ∃ e : ℕ → ℝ, Rapid e ∧ ∀ p, Family p → ∀ s : ℝ, |s| = 1 → Summable (sideJump p s) ∧
      ∀ k, |sidePeak p k s - sideLimit p s| ≤ e k := by
  obtain ⟨e,he,h⟩ := peak_control hm hP
  exact ⟨tail e,he.absoluteTail,fun p hp s hs => rapid_series he
    (a := fun k => sidePeak p k s) (b := sideJump p s) (fun _ => rfl) (h p hp s hs)⟩

theorem peak_stabilizes (hm : Mixing) (hP : PairMoment) :
    ∃ e : ℕ → ℝ, Rapid e ∧ ∀ p, Family p → Summable (jump p) ∧
      ∀ k, |peak p k - limitPeak p| ≤ e k := by
  obtain ⟨e,he,h⟩ := peak_control hm hP
  refine ⟨tail e,he.absoluteTail,fun p hp => rapid_series he
    (a := peak p) (b := jump p) (fun _ => rfl) (fun k => ?_)⟩
  rw [jump,peak_max hp,peak_max hp]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (h p hp 1 abs_one k)
    (h p hp (-1) (by norm_num) k))

theorem converge_side (hm : Mixing) (hP : PairMoment) {p : ℕ → Row} (hp : Family p)
    {s : ℝ} (hs : |s| = 1) :
    Tendsto (fun k => sidePeak p k s) atTop (𝓝 (sideLimit p s)) := by
  obtain ⟨e,he,h⟩ := side_stabilizes hm hP
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by
    rw [Real.norm_eq_abs]; exact (h p hp s hs).2 k) he.tends

lemma converge_peak (hm : Mixing) (hP : PairMoment) {p : ℕ → Row} (hp : Family p) :
    Tendsto (peak p) atTop (𝓝 (limitPeak p)) := by
  obtain ⟨e,he,h⟩ := peak_stabilizes hm hP
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by
    rw [Real.norm_eq_abs];exact (h _ hp).2 k) he.tends

theorem limit_max (hm : Mixing) (hP : PairMoment) {p : ℕ → Row} (hp : Family p) :
    limitPeak p = max (sideLimit p 1) (sideLimit p (-1)) := by
  have h := (converge_side hm hP hp abs_one).max
    (converge_side hm hP hp (by norm_num : |(-1:ℝ)| = 1))
  exact tendsto_nhds_unique (converge_peak hm hP hp)
    (h.congr (fun k => (peak_max hp k).symm))

theorem side_limit (hm : Mixing) (hP : PairMoment) {s : ℝ} (hs : |s| = 1) :
    Rapid (fun d => sideLimit (weight d) s - sideLimit tilt s) := by
  obtain ⟨e,he,h⟩ := side_stabilizes hm hP
  have hr := diagonal hm hP hs
  have hh : Rapid (fun d => |sidePeak (weight d) d s - sidePeak tilt d s|) :=
    hr.of_le (fun d => le_of_eq (abs_abs _))
  apply ((he.add hh).add he).of_le
  intro d
  apply le_trans _ (le_abs_self _)
  have h1 := abs_le.mp ((h (weight d) (.inr ⟨d,rfl⟩) s hs).2 d)
  have h2 := abs_le.mp ((h tilt (.inl rfl) s hs).2 d)
  have h3 := abs_le.mp (le_refl |sidePeak (weight d) d s - sidePeak tilt d s|)
  apply abs_le.mpr
  constructor <;> linarith only [h1,h2,h3]

theorem peak_limit (hm : Mixing) (hP : PairMoment) :
    Rapid (fun d => limitPeak (weight d) - limitPeak tilt) := by
  have h1 := side_limit hm hP abs_one
  have h2 := side_limit hm hP (by norm_num : |(-1:ℝ)| = 1)
  have h (f : ℕ → ℝ) (hf : Rapid f) : Rapid (fun d => |f d|) :=
    hf.of_le fun _ => le_of_eq (abs_abs _)
  apply ((h _ h1).add (h _ h2)).of_le
  intro d
  rw [limit_max hm hP (.inr ⟨d,rfl⟩),limit_max hm hP (.inl rfl)]
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  exact (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))).trans (le_abs_self _)

theorem peak_bounds (hm : Mixing) (hP : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Family p → floorConstant ≤ limitPeak p ∧ limitPeak p ≤ C := by
  obtain ⟨e,he,h⟩ := peak_stabilizes hm hP
  obtain ⟨A,hA,ha⟩ := profile_bound
  refine ⟨A*scale 0+|e 0|,add_nonneg (mul_nonneg hA (scale_pos _).le) (abs_nonneg _),
    fun p hp => ?_⟩
  constructor
  · have hs := he.tends.const_add (limitPeak p)
    rw [add_zero] at hs
    apply ge_of_tendsto hs
    exact Filter.Eventually.of_forall fun k => by
      linarith [(abs_le.mp ((h p hp).2 k)).2,floor_le hp k]
  have hu := peak_le (ha p hp 0)
  linarith [(abs_le.mp ((h p hp).2 0)).1,le_abs_self (e 0)]

end
end Energy.Increment.Grid
