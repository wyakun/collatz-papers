module

public import Weights.Covers
public import Weights.PathMeasure

/-! Mass distribution at discrete radii, for arbitrary covers and arbitrary target sets. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Metric MeasureTheory
open scoped ENNReal NNReal

variable {A : Set Two} {ν : Measure Ω} {g : ℝ≥0∞ → ℝ≥0∞}

lemma cyl_of_small {s : Set Two} {z : Ω} (hz : address z ∈ s) {n : ℕ}
    (hs : ediam s ≤ sizeAt n) : address ⁻¹' s ⊆ cyl (takeBits n z) := by
  intro y hy
  have hh := (ediam_le_iff.mp hs) (address y) hy _ hz
  rw [edist_dist] at hh
  exact (address_dist y z n).mp ((ENNReal.ofReal_le_ofReal_iff (rad_pos _).le).mp hh)

lemma charge_small (h0 : Tendsto (fun n => g (sizeAt n)) atTop (𝓝 0))
    (B : Set Ω) (ν : Measure Ω) (M : ℝ≥0∞) (i : ℕ)
    (hb : ∀ z ∈ B, ∀ n ≥ i, M * ν (cyl (takeBits n z)) ≤ g (sizeAt n))
    (s : Set Two) (hs : ediam s ≤ sizeAt i) :
    M * ν (address ⁻¹' s ∩ B) ≤ g (ediam s) := by
  rcases (address ⁻¹' s ∩ B).eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp [he]
  have h (n : ℕ) (hn : i ≤ n) (hd : ediam s ≤ sizeAt n) :
      M * ν (address ⁻¹' s ∩ B) ≤ g (sizeAt n) := by
    apply le_trans _ (hb z hz.2 _ hn)
    exact mul_le_mul_right (measure_mono
      (Set.inter_subset_left.trans (cyl_of_small hz.1 hd))) _
  rcases eq_zero_or_pos (ediam s) with he|he
  · refine le_trans ?_ (show (0:ℝ≥0∞) ≤ g (ediam s) from bot_le)
    apply ge_of_tendsto h0
    exact (eventually_ge_atTop i).mono fun n hn => h n hn (he.le.trans (sizeAt_pos _).le)
  obtain ⟨n,he⟩ := diameter_scale he (hs.trans ((sizeAt_anti (Nat.zero_le i)).trans
    (by simp [sizeAt,rad])))
  rw [he]
  exact h _ (sizeAt_strict.le_iff_ge.mp (he.ge.trans hs)) he.le

theorem mass_lower [IsProbabilityMeasure ν] (hA : ∀ᵐ z ∂ν, address z ∈ A)
    (h0 : Tendsto (fun n => g (sizeAt n)) atTop (𝓝 0))
    (h : ∀ M : ℝ, 0 < M → ∀ᵐ z ∂ν, ∀ᶠ n in atTop,
      ENNReal.ofReal (M*ν.real (cyl (takeBits n z))) ≤ g (sizeAt n)) :
    Measure.mkMetric g A = ∞ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro M
  rcases eq_zero_or_pos M with rfl|hM
  · simp
  let B (i : ℕ) : Set Ω := {z | address z ∈ A ∧ ∀ n ≥ i,
    (M:ℝ≥0∞)*ν (cyl (takeBits n z)) ≤ g (sizeAt n)}
  have hm : Monotone B := fun _ _ hij _ hz => ⟨hz.1,fun n hn => hz.2 n (hij.trans hn)⟩
  have hu : 1 ≤ ν (⋃ i, B i) := by
    rw [← measure_univ (μ := ν)]
    apply measure_mono_ae
    filter_upwards [hA,h M (by exact_mod_cast hM)] with z hz he
    obtain ⟨i,hi⟩ := eventually_atTop.1 he
    intro _
    refine Set.mem_iUnion.mpr ⟨i,hz,fun n hn => ?_⟩
    have ht := hi n hn
    rwa [ENNReal.ofReal_mul M.coe_nonneg,ENNReal.ofReal_coe_nnreal,
      measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
  apply le_trans (b := (M:ℝ≥0∞)*ν (⋃ i, B i)) (by simpa using mul_le_mul_right hu (M:ℝ≥0∞))
  rw [hm.measure_iUnion,ENNReal.mul_iSup]
  apply iSup_le
  intro i
  let μ := (M:ℝ≥0∞) • OuterMeasure.map address (OuterMeasure.restrict (B i) ν.toOuterMeasure)
  have ht : μ ≤ OuterMeasure.mkMetric g := by
    apply OuterMeasure.le_mkMetric g μ _ (sizeAt_pos i)
    simp only [μ,smul_apply,OuterMeasure.map_apply,OuterMeasure.restrict_apply,
      smul_eq_mul,Measure.toOuterMeasure_apply]
    exact charge_small h0 (B i) ν M i fun _ hz => hz.2
  have he := ht A
  rw [OuterMeasure.coe_mkMetric] at he
  have hp : address ⁻¹' A ∩ B i = B i := Set.inter_eq_self_of_subset_right (fun _ hz => hz.1)
  simpa only [μ,smul_apply,OuterMeasure.map_apply,OuterMeasure.restrict_apply,
    hp,smul_eq_mul,Measure.toOuterMeasure_apply] using he

end
end Collatz.Weights
