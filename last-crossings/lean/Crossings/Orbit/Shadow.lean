module
public import Crossings.Orbit.CutWeights
public import Crossings.Geometry.Budget
public import Crossings.Finite.Speed

/-! A shadow interval carries a single affine constant, independent of all intermediate dates. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

/-- The intercept lies on an affine line of vertical parameter in K. -/
def Chart (h : ℝ) (z : W.scale.L) : Prop :=
  ∃ a : W.scale.K, W.S (W.I h) = z + W.X (W.I h) * a.val

variable {c d h : ℝ} {z : W.scale.L}

theorem chart_integral (g : W.Chart c z) : z ∈ W.scale.O := by
  obtain ⟨a,e⟩ := g
  rw [eq_sub_of_add_eq (Eq.symm e)]
  exact W.scale.O.sub_mem (W.S_int _) (W.scale.O.mul_mem (W.X_unit _).mem
    (W.small_integral a.property))

theorem chart_iff (hz : z ∈ W.scale.O) :
    W.Chart h z ↔ ∀ v, W.S (W.I h) - z ≠ 0 →
      W.scale.w v (W.X (W.I h)) ≤ W.scale.w v (W.S (W.I h) - z) := by
  constructor
  · rintro ⟨a,e⟩ v hn
    rw [e,add_sub_cancel_left] at hn ⊢
    exact (W.weighted_small _ _ _ hn).ge
  · intro w
    let k := (W.S (W.I h) - z) / W.X (W.I h)
    have mem : k ∈ W.scale.O := by
      unfold k
      rw [div_eq_mul_inv]
      exact W.scale.O.mul_mem (W.scale.O.sub_mem (W.S_int _) hz) (W.X_unit _).inv.mem
    have sm : k ∈ W.scale.K := by
      apply W.scale.zero_rates mem
      intro v
      by_cases e : W.S (W.I h) - z = 0
      · simp [k,e]
      rw [show k = (W.S (W.I h) - z) / W.X (W.I h) from rfl,
        W.scale.w_div v e (W.X_ne _),sub_nonneg]
      exact w v e
    refine ⟨⟨k,sm⟩,?_⟩
    change _ = z + W.X (W.I h) * ((W.S (W.I h)-z)/W.X (W.I h))
    rw [mul_div_cancel₀ _ (W.X_ne _),add_sub_cancel]

theorem between_chart (hc : c ∈ W.band) (hd : d ∈ W.band)
    (lc : W.Chart c z) (ld : W.Chart d z) (hh : h ∈ Icc c d) : W.Chart h z := by
  have hz := W.chart_integral lc
  have l := (W.chart_iff hz).mp lc
  have r := (W.chart_iff hz).mp ld
  apply (W.chart_iff hz).mpr
  intro v
  by_cases ne : v = v3
  · subst v
    rw [show W.S (W.I h) - z = (W.S (W.I h) - W.S (W.I c)) + (W.S (W.I c) - z) by ring]
    exact W.w_sum_bound _ _ (W.diff_right hh.1)
      (fun hn => (W.X_three_mono hc (W.closed_band hc hd hh) hh.1).trans (l _ hn))
  · rw [show W.S (W.I h) - z =
      -(W.S (W.I d) - W.S (W.I h)) + (W.S (W.I d) - z) by ring]
    apply W.w_sum_bound
    · intro hn
      rw [W.scale.w_neg]
      exact W.diff_left (W.closed_band hc hd hh) hh.2 (neg_ne_zero.mp hn) v ne
    · intro hn
      exact (W.X_mono (W.closed_band hc hd hh) hd hh.2 v ne).trans (r _ hn)

theorem shadow_chart (c d : ℝ) (hc : c ∈ W.band) (hd : d ∈ W.band) (_ : c < d)
    (s : W.Shadow c d) : ∃ z, ∀ h ∈ Icc c d, W.Chart h z := by
  obtain ⟨z,a,b,ea,eb⟩ := s
  exact ⟨z,fun _ hh => W.between_chart hc hd ⟨a,ea⟩ ⟨b,eb⟩ hh⟩

theorem chart_diff (z z' : W.scale.L) {h : ℝ} (g : W.Chart h z) (g' : W.Chart h z')
    (ne : z ≠ z') (v : Place) : W.scale.w v (z-z') = W.scale.w v (W.X (W.I h)) := by
  obtain ⟨a,ha⟩ := g
  obtain ⟨b,hb⟩ := g'
  have e : z-z' = W.X (W.I h) * (b-a).val := by
    change _ = W.X (W.I h) * (b.val-a.val)
    rw [mul_sub]
    rw [eq_sub_of_add_eq ha.symm,eq_sub_of_add_eq hb.symm]
    ring
  have m := sub_ne_zero.mpr ne
  rw [e] at m ⊢
  exact W.weighted_small _ _ _ m

theorem chart_unique (c d : ℝ) (hc : c ∈ W.band) (hd : d ∈ W.band) (lt : c < d)
    (z z' : W.scale.L) (g : W.Chart c z) (k : W.Chart d z)
    (g' : W.Chart c z') (k' : W.Chart d z') : z = z' := by
  by_contra ne
  exact (W.X_two_strict hc hd lt).ne
    ((W.chart_diff z z' g g' ne v2).symm.trans (W.chart_diff z z' k k' ne v2))

theorem common_chart (h : c ≤ d) (sub : Icc c d ⊆ W.removed W.Shadow) :
    ∃ z, ∀ u ∈ Icc c d, W.Chart u z :=
  W.glue_segment W.shadow_chart W.chart_unique h sub

theorem shadow_of_segment (h : c ≤ d) (sub : Icc c d ⊆ W.removed W.Shadow) : W.Shadow c d := by
  obtain ⟨z,hz⟩ := W.common_chart h sub
  obtain ⟨a,ha⟩ := hz c (left_mem_Icc.mpr h)
  obtain ⟨b,hb⟩ := hz d (right_mem_Icc.mpr h)
  exact ⟨z,a,b,ha,hb⟩

theorem shadow_class (s : W.Shadow c d) : W.BClass (W.q c) (W.q d) := by
  obtain ⟨z,a,b,ha,hb⟩ := s
  rw [W.BClass_iff (W.at_I c) (W.at_I d) (W.I_lim c) (W.I_lim d),ha,hb,add_sub_add_left_eq_sub]
  exact W.scale.B.sub_mem
    (W.scale.B.mul_mem (W.X_B _) (W.small_B b.property))
    (W.scale.B.mul_mem (W.X_B _) (W.small_B a.property))

theorem link : W.Link W.Shadow W.BClass :=
  fun _ _ h sub => W.shadow_class (W.shadow_of_segment h sub)

theorem chart_value {b : ℕ → ℚ} (hb : seq U b = (W.N 0 + z).val)
    (chart : W.Chart h z) : Finite.ShadowValue W h b := by
  obtain ⟨a,ha⟩ := chart
  let i := W.I h
  have e : W.N i - (W.N 0 + z) / W.X i = a.val := by
    apply mul_left_cancel₀ (W.X_ne i)
    rw [mul_sub,mul_div_cancel₀ _ (W.X_ne i)]
    change W.X i * W.N i - W.N 0 = z + W.X i * a.val at ha
    rw [← sub_sub,ha,add_sub_cancel_left]
  have r : seq U (fun n => along (x n) (-(b n)) (i n)) = a.val.val := by
    have base : seq U (fun n => (step^[i n] (x n):ℚ) -
        b n / Finite.px (x n) (i n)) = a.val.val := by
      change seq U (fun n => (step^[i n] (x n):ℚ)) - seq U b /
        seq U (fun n => Finite.px (x n) (i n)) = _
      rw [W.N_val (W.at_I h),hb,W.X_val (W.at_I h)]
      exact congrArg Subtype.val e
    rw [← base]
    exact seq_eq.mpr (Eventually.of_forall fun n => by
      rw [Finite.along_eq,neg_div,sub_eq_add_neg])
  apply (W.scale.mem_small _).mp
  rw [r]
  exact a.property

theorem common : Finite.Common W W.Shadow := by
  intro c d h sub
  obtain ⟨z,hz⟩ := W.common_chart h.le sub
  exact ⟨W.scale.realiz (W.N 0+z),fun t ht => W.chart_value (W.scale.seq_realiz _) (hz t ht)⟩

end Crossings.Geometry.Window
