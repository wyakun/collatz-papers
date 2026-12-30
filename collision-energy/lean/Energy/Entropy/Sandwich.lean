module

public import Energy.Entropy.Upper

@[expose] public section

/-! Pass from affine bounds with arbitrary nearby slopes to uniform limits. -/

namespace Energy.Entropy
open Real Finset Filter Topology
noncomputable section

variable {α ι : Type} {l : Filter α} {f : α → ι → ℝ} {x : α → ℝ} {c a : ℝ}

lemma lower_ratio (ht : Tendsto x l atTop) (ha : 0 < a)
    (hl : ∀ b, a < b → ∃ B : ℝ, ∀ᶠ y in l, ∀ i, c*(x y/b)-B ≤ f y i)
    {z : ℝ} (hz : z < c/a) :
    ∀ᶠ y in l, ∀ i, z < f y i / x y := by
  have hc : ContinuousAt (fun b : ℝ => c/b) a :=
    continuousAt_const.div continuousAt_id ha.ne'
  have he : ∀ᶠ b : ℝ in 𝓝[>] a, a < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hz'⟩ := (he.and
    ((hc.continuousWithinAt (s := Set.Ioi a)).tendsto.eventually_const_lt hz)).exists
  obtain ⟨B,hB⟩ := hl b hb
  have hh : Tendsto (fun y => c/b - B/x y) l (𝓝 (c/b)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := c/b)).sub
        (tendsto_const_nhds.div_atTop ht : Tendsto (fun y => B/x y) l (𝓝 0))
  filter_upwards [hh.eventually_const_lt hz', hB, ht.eventually_gt_atTop 0] with y hy h hxy
  intro i
  refine lt_of_lt_of_le hy (le_trans ?_ (div_le_div_of_nonneg_right (h i) hxy.le))
  rw [sub_div]
  have : 0 < b := ha.trans hb
  exact le_of_eq (by field_simp)

lemma upper_ratio (ht : Tendsto x l atTop) (ha : 0 < a)
    (hu : ∀ b, 0 < b → b < a → ∃ B : ℝ, ∀ᶠ y in l, ∀ i, f y i ≤ c*(x y/b)+B)
    {z : ℝ} (hz : c/a < z) :
    ∀ᶠ y in l, ∀ i, f y i / x y < z := by
  have hc : ContinuousAt (fun b : ℝ => c/b) a :=
    continuousAt_const.div continuousAt_id ha.ne'
  have he : ∀ᶠ b : ℝ in 𝓝[<] a, b < a := self_mem_nhdsWithin
  have ho : ∀ᶠ b : ℝ in 𝓝[<] a, 0 < b :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ha)
  obtain ⟨b,hb,ho',hz'⟩ := (he.and (ho.and
    ((hc.continuousWithinAt (s := Set.Iio a)).tendsto.eventually_lt_const hz))).exists
  obtain ⟨B,hB⟩ := hu b ho' hb
  have hh : Tendsto (fun y => c/b + B/x y) l (𝓝 (c/b)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := c/b)).add
        (tendsto_const_nhds.div_atTop ht : Tendsto (fun y => B/x y) l (𝓝 0))
  filter_upwards [hh.eventually_lt_const hz', hB, ht.eventually_gt_atTop 0] with y hy h hxy
  intro i
  refine lt_of_le_of_lt (le_trans (div_le_div_of_nonneg_right (h i) hxy.le) ?_) hy
  rw [add_div]
  exact le_of_eq (by field_simp)

theorem sandwich (ht : Tendsto x l atTop) (ha : 0 < a)
    (hl : ∀ b, a < b → ∃ B : ℝ, ∀ᶠ y in l, ∀ i, c*(x y/b)-B ≤ f y i)
    (hu : ∀ b, 0 < b → b < a → ∃ B : ℝ, ∀ᶠ y in l, ∀ i, f y i ≤ c*(x y/b)+B)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ y in l, ∀ i, |f y i / x y - c / a| < ε := by
  filter_upwards [lower_ratio ht ha hl (sub_lt_self _ he),
    upper_ratio ht ha hu (lt_add_of_pos_right _ he)] with y h h'
  intro i
  exact abs_sub_lt_iff.mpr ⟨by linarith only [h' i],by linarith only [h i]⟩

end
end Energy.Entropy
