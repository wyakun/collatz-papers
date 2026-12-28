module
public import Crossings.Applications.Windows

/-! One shared parameter for each selected connected set. The upper
bound is unconditional and valid at a fixed parameter budget. -/
@[expose] public section
noncomputable section
namespace Crossings.Finite
open Filter Arithmetic External Geometry MeasureTheory
open scoped Classical Topology

variable {U : Ultrafilter ℕ} {x N : ℕ → ℕ} {a b : ℕ → ℝ}
    {A D : ℝ} {k r s : ℕ} {C : Format}

/-- The list works on the entire union, before the compact approximation. -/
theorem component_list (W : Window U (size N) N x) (E : Fin r → Set ℝ)
    (conn : ∀ i, IsConnected (E i)) (sub : (⋃ i, E i) ⊆ W.removed W.Shadow) :
    ∃ B : ℕ → Finset ℂ, (∀ n, (B n).card ≤ r) ∧
      ∀ h ∈ ⋃ i, E i, ∃ z : ℕ → ℚ, ShadowValue W h z ∧ ∀ n, (z n : ℂ) ∈ B n := by
  choose w hw using fun i => W.common_component (conn i) ((Set.subset_iUnion E i).trans sub)
  let z := fun i => W.scale.realiz (W.N 0 + w i)
  refine ⟨fun n => Finset.univ.image (fun i => (z i n : ℂ)),fun n =>
    Finset.card_image_le.trans (by simp),?_⟩
  intro h hh
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
  exact ⟨z i,W.chart_value (W.scale.seq_realiz _) (hw i h hi),fun n =>
    Finset.mem_image_of_mem (fun j => (z j n : ℂ)) (Finset.mem_univ i)⟩

theorem Mode.component_upper (mode : Mode) (W : Window U (size N) N x)
    (k : ℕ) (f : FullFormat C)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))
    (lo : Ends U N a A) (hi : Ends U N b D)
    (rs : r ≤ s) (E : Fin r → Set ℝ) (conn : ∀ i, IsConnected (E i))
    (ms : ∀ i, MeasurableSet (E i))
    (sub : (⋃ i, E i) ⊆ W.removed W.Shadow ∩ Set.Ioo A D) :
    mode.inner U k C x N a b s ≤ ((D-A-volume.real (⋃ i, E i))/Real.log 2)^k := by
  let V := ⋃ i, E i
  have within : V ⊆ W.removed W.Shadow := sub.trans Set.inter_subset_left
  have sb := within.trans (W.removed_subset _)
  have fin : volume V ≠ ⊤ := measure_ne_top_of_subset sb W.band_finite
  obtain ⟨B,hB,lists⟩ := component_list W E conn within
  have eps (δ : ℝ) (p : 0 < δ) :
      mode.inner U k C x N a b s ≤ ((D-A-volume.real V + 2*δ)/Real.log 2)^k := by
    obtain ⟨K,hK,c,l⟩ := compact_loss (MeasurableSet.iUnion ms) fin p
    rw [measureReal_sdiff hK c.measurableSet fin] at l
    have lt : volume.real V - 2*δ < volume.real K := by linarith
    apply le_of_tendsto (mode.inner_lim W band k s C)
    filter_upwards [self_mem_nhdsWithin] with β hb
    have cap := mode.F_upper W band lo hi (k:=k) f hb (fun n => (hB n).trans rs) c
      (fun _ y => ⟨sb (hK y),(sub (hK y)).2⟩) (fun h hh => lists h (hK hh)) lt
    rwa [← sub_div,sub_sub_eq_add_sub,add_sub_right_comm] at cap
  have t := (((tendsto_const_nhds (x:=D-A-volume.real V)).add
    ((tolerance_lim (le_refl atTop)).const_mul 2)).div_const (Real.log 2)).pow k
  rw [mul_zero,add_zero] at t
  exact ge_of_tendsto t (Eventually.of_forall fun n => eps _ (tolerance_pos n))

variable (st : Schlickewei) (np : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    NewtonPuiseux K)
include st np

/-- The fixed-budget bounds allow an empty family and overlapping sets. -/
theorem component_bounds (W : Window U (size N) N x) (mode : Mode)
    (hk : 0 < k) (f : FullFormat C)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))
    (lo : Ends U N a A) (hi : Ends U N b D) (ad : A < D)
    (rs : r ≤ s) (E : Fin r → Set ℝ) (conn : ∀ i, IsConnected (E i))
    (ms : ∀ i, MeasurableSet (E i))
    (sub : (⋃ i, E i) ⊆ W.removed W.Shadow ∩ Set.Ioo A D) :
    (volume.real (W.G W.Shadow ∩ Set.Ioo A D)/Real.log 2)^k ≤ mode.inner U k C x N a b s ∧
    mode.inner U k C x N a b s ≤ ((D-A-volume.real (⋃ i, E i))/Real.log 2)^k := by
  refine ⟨?_,mode.component_upper W k f band lo hi rs E conn ms sub⟩
  apply le_of_tendsto (optimal_count st np W mode hk f band lo hi ad).2
  exact (eventually_ge_atTop s).mono fun _ le => mode.inner_anti W band k C le

/-- If at most s connected sets cover the removed part of the band, the
limit as the tolerance decreases to zero at that fixed budget is already the minimax value. -/
theorem component_exact (W : Window U (size N) N x) (mode : Mode)
    (hk : 0 < k) (f : FullFormat C)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))
    (lo : Ends U N a A) (hi : Ends U N b D) (ad : A < D)
    (rs : r ≤ s) (E : Fin r → Set ℝ) (conn : ∀ i, IsConnected (E i))
    (ms : ∀ i, MeasurableSet (E i))
    (cover : (⋃ i, E i) = W.removed W.Shadow ∩ Set.Ioo A D) :
    mode.inner U k C x N a b s = (volume.real (W.G W.Shadow ∩ Set.Ioo A D)/Real.log 2)^k := by
  obtain ⟨l,u⟩ := component_bounds st np W mode hk f band lo hi ad rs E conn ms cover.subset
  have left := ends_mono W (bit_min_lim W) lo (band.mono fun _ h => h.1)
  have right := ends_mono W hi (bit_end_lim W) (band.mono fun _ h => h.2.2)
  rw [cover,← W.volume_split W.Shadow left ad.le right,add_sub_cancel_right] at u
  exact le_antisymm u l

end Crossings.Finite
