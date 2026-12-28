module
public import Crossings.Finite.Minimax

/-! The full-band count in the absence of common parameters. A sample
need only pass the specified finite tests eventually. This allows
algebraic relations involving more terms than the test format permits. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Crossings.Finite Geometry Filter Function MeasureTheory
open scoped Classical Topology

variable {k : ℕ} {U : Ultrafilter ℕ} {x N : ℕ → ℕ} {a b β : ℕ → ℝ}
  {A D : ℝ} {C : Format}

/-- Stability at one limiting tuple of levels, for a fixed sequence of
tolerances. The assertion quantifies over all sequences of dates. -/
def Passes (W : Window U (size N) N x) (C : Format) (β : ℕ → ℝ)
    (v : Fin k → ℝ) : Prop :=
  ∀ j : ℕ → Fin k → ℕ, (∀ᶠ n in (U : Filter ℕ), ∀ i, j n i ≤ N n) →
    (∀ i, Lim U (size N) (fun n => j n i) (W.q (v i))) →
    ∀ᶠ n in (U : Filter ℕ), Injective (j n) ∧
      Pass C ∅ (Finite.cap N β n) (shortcut (x n) ∘ j n)

section Stability

variable {W : Window U (size N) N x} {v : Fin k → ℝ}

/-- Taking the canonical dates also proves distinctness of the levels. -/
theorem Passes.injective (pass : Passes W C β v) : Injective v := by
  obtain ⟨_,h,_⟩ := (pass (fun n i => W.date (W.q (v i)) n)
    (Eventually.of_forall fun _ _ => W.date_le _ _) (fun _ => W.date_lim (W.q_mem _))).exists
  exact fun i j e => h (by simp only [e])

/-- A bad allowed move on a large set of windows would yield a bad
sequence of dates with the prescribed limits. -/
theorem Passes.level_stable (pass : Passes W C β v)
    (hk : 0 < k) (lo : Ends U N a A) (hi : Ends U N b D)
    (tb : Tendsto β (U : Filter ℕ) (𝓝 0))
    (mem : ∀ i, v i ∈ Set.Ioo A D ∧ v i ∈ W.band ∧ ContinuousAt W.q (v i))
    (m : ℕ → Fin k → ℕ) (lim : ∀ i, Lim U (scale N) (fun n => m n i) (v i)) :
    ∀ᶠ n in (U : Filter ℕ), (∀ i, m n i ∈ levels (a n) (b n)) ∧
      Levels C ∅ (x n) (N n) (a n) (b n) (β n) (m n) := by
  have margins := eventually_all.mpr fun i => level_inside W lo hi tb (mem i).1 (lim i)
  have inj := injective_lim pass.injective lim
  by_contra bad
  have e : ∀ᶠ n in (U : Filter ℕ), ∃ j : Fin k → ℕ,
      (∀ i, Reaches (x n) (N n) (Finite.cap N β n) (m n i) (j i)) ∧
      ¬ (Injective j ∧ Pass C ∅ (Finite.cap N β n) (shortcut (x n) ∘ j)) := by
    filter_upwards [(not_eventually.mp bad).eventually,margins,inj] with n hn hm h
    by_contra! all
    apply hn
    refine ⟨fun i => (hm i).1,fun i => (hm i).2,h,fun j hj => ?_⟩
    obtain ⟨ij,p⟩ := all j hj
    exact ⟨ij,fun _ hb => p.mono (Finset.Subset.refl _) (hb ⟨0,hk⟩)⟩
  obtain ⟨j,hj⟩ := select_eventually e
  have t (i) := level_stable_aux W tb (mem i).2.1 (mem i).2.2 (lim i)
    (j := fun n => j n i) (hj.mono fun _ h => h.1 i)
  have ok := pass j (eventually_all.mpr fun i => (t i).1) (fun i => (t i).2)
  obtain ⟨_,fail,succ⟩ := (hj.and ok).exists
  exact fail.2 succ

end Stability

/-- Delete the countably many discontinuities of the crossing clock
before applying the compact grid estimate. This does not reduce its mass. -/
theorem level_lower_of_passes (W : Window U (size N) N x)
    (lo : Ends U N a A) (hi : Ends U N b D) (ad : A < D) (hk : 0 < k)
    (sub : Set.Ioo A D ⊆ W.band) (tb : Tendsto β (U : Filter ℕ) (𝓝 0))
    (passes : ∀ᵐ v : Fin k → ℝ ∂volume, (∀ i, v i ∈ Set.Ioo A D) → Passes W C β v)
    {r : ℝ} (lt : r < ((D-A) / Real.log 2) ^ k) :
    ∀ᶠ n in (U : Filter ℕ),
      r < levelCount k C ∅ (x n) (N n) (a n) (b n) (β n) / (N n:ℝ)^k := by
  let S := Set.Ioo A D \ {y | ¬ ContinuousAt W.q y}
  have ms : MeasurableSet S := measurableSet_Ioo.diff W.jump_countable.measurableSet
  have fin : volume S ≠ ⊤ :=
    measure_ne_top_of_subset (Set.sdiff_subset.trans sub) W.band_finite
  have vol : volume.real S = D-A := by
    refine Eq.trans ?_ (Real.volume_real_Ioo_of_le ad.le)
    unfold S Measure.real
    rw [measure_sdiff_null (W.jump_countable.measure_zero volume)]
  rw [← vol, div_pow, lt_div_iff₀ (pow_pos log_two_pos _)] at lt
  have h := grid_number (D := fun n => levels (a n) (b n))
    (P := fun n => Levels C ∅ (x n) (N n) (a n) (b n) (β n)) (scale_grow W) ms fin
    (fun _ hy => (W.band_pos (sub hy.1)).le) (by
      filter_upwards [passes] with v hv
      intro hvS
      exact (hv (fun i => (hvS i).1)).level_stable hk lo hi tb
        (fun i => ⟨(hvS i).1,sub (hvS i).1,not_not.mp (hvS i).2⟩)) lt
  filter_upwards [h] with n hn
  apply (mul_lt_mul_iff_left₀ (pow_pos log_two_pos k)).mp
  simpa only [levelCount,scale,div_pow,div_div_eq_mul_div,mul_div_right_comm] using hn

section Limits

variable (mode : Mode) (W : Window U (size N) N x)
  (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))
  (lo : Ends U N a A) (hi : Ends U N b D)

include W band lo hi

/-- The number of all ordered tuples gives the universal upper bound. -/
theorem inner_le_width (k s : ℕ) (C : Format) :
    mode.inner U k C x N a b s ≤ ((D-A) / Real.log 2) ^ k := by
  apply le_of_tendsto (mode.inner_lim W band k s C)
  filter_upwards with β
  refine le_of_tendsto_of_tendsto (mode.F_lim W band k s C β)
    ((levels_lim W band lo hi).pow k) ?_
  filter_upwards with n
  obtain ⟨B,_,eq⟩ := best_attained s (mode.count k C (x n) (N n) (a n) (b n) β)
  have cnt : mode.count k C (x n) (N n) (a n) (b n) β B ≤ (levels (a n) (b n)).card ^ k := by
    cases mode <;> exact number_le _ _ _
  rw [Mode.rate,← eq,div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast cnt

/-- The limit in Theorem 6.1 for the empty parameter list. For each
fixed arity one may choose a different full-measure set of levels for
each sequence of vanishing tolerances. -/
theorem inner_eq_width (ad : A < D) (hk : 0 < k) (C : Format)
    (passes : ∀ β : ℕ → ℝ, Tendsto β (U : Filter ℕ) (𝓝 0) →
      ∀ᵐ v : Fin k → ℝ ∂volume, (∀ i, v i ∈ Set.Ioo A D) → Passes W C β v) :
    mode.inner U k C x N a b 0 = ((D-A) / Real.log 2) ^ k := by
  refine le_antisymm (inner_le_width mode W band lo hi k 0 C) ?_
  by_contra! bad
  obtain ⟨r,lt,gt⟩ := exists_between bad
  obtain ⟨β,B,_,tb,hB,fail⟩ := mode.low_witness W band lt
  have empty : B = fun _ => ∅ := funext fun n =>
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hB n))
  rw [empty] at fail
  have left := ends_mono W (bit_min_lim W) lo (band.mono fun _ h => h.1)
  have right := ends_mono W hi (bit_end_lim W) (band.mono fun _ h => h.2.2)
  have sub : Set.Ioo A D ⊆ W.band := Set.Ioo_subset_Ioo left right
  have l := level_lower_of_passes W lo hi ad hk sub tb (passes β tb) gt
  obtain ⟨_,u,v⟩ := (l.and fail).exists
  exact u.not_ge v.le

end Limits

/-- Once equality holds in every positive arity, the roots are already
equal to the full width throughout that range. -/
theorem arity_of_inner_eq (mode : Mode) {w : ℝ} (hw : 0 ≤ w)
    (eq : ∀ k : ℕ, 0 < k → mode.inner U k C x N a b 0 = w ^ k) :
    Tendsto (fun k : ℕ => (mode.inner U k C x N a b 0) ^ (k:ℝ)⁻¹) atTop (𝓝 w) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [eq k hk, Real.pow_rpow_inv_natCast hw hk.ne']

end Crossings.Sharp
