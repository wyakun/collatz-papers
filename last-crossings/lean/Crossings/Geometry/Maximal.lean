module
public import Crossings.Geometry.Cantor
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! Pair obstructions and both maximality assertions. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


variable {μ : Measure ℝ} {A E : Set ℝ} {C S : ℝ → ℝ → Prop} {P : Event}

theorem positive_split [NullSingletonClass μ] (hm : MeasurableSet A) (ha : 0 < μ A) :
    ∃ z : ℝ, 0 < μ (Iio z ∩ A) ∧ 0 < μ (Ioi z ∩ A) := by
  obtain ⟨x,_,y,_,sx,sy,hxy⟩ := supported_pair ha hm
  have aux : ∀ u ∈ (μ.restrict A).support, ∀ v ∈ (μ.restrict A).support, u < v →
      ∃ z : ℝ, 0 < μ (Iio z ∩ A) ∧ 0 < μ (Ioi z ∩ A) := by
    intro u hu v hv lt
    obtain ⟨z,uz,zv⟩ := exists_between lt
    refine ⟨z,?_,?_⟩
    · rw [← Measure.restrict_apply measurableSet_Iio]
      exact ((μ.restrict A).mem_support_iff_forall _).mp hu _ (Iio_mem_nhds uz)
    · rw [← Measure.restrict_apply measurableSet_Ioi]
      exact ((μ.restrict A).mem_support_iff_forall _).mp hv _ (Ioi_mem_nhds zv)
  exact (lt_or_gt_of_ne hxy).elim (aux _ sx _ sy) (aux _ sy _ sx)

theorem pair_obstruction [SigmaFinite μ] [NullSingletonClass μ]
    (hm : MeasurableSet A) (ha : 0 < μ A) (Q : (Fin 2 → ℝ) → Prop)
    (bad : ∀ v, (∀ i, v i ∈ A) → v 0 < v 1 → ¬ Q v) :
    ¬ (∀ᵐ v ∂Measure.pi (fun _ : Fin 2 => μ), (∀ i, v i ∈ A) → Q v) := by
  obtain ⟨z,l,r⟩ := positive_split hm ha
  let D : Fin 2 → Set ℝ := ![Iio z ∩ A, Ioi z ∩ A]
  have p : 0 < Measure.pi (fun _ : Fin 2 => μ) (Set.pi univ D) := by
    rw [Measure.pi_pi,Fin.prod_univ_two]
    exact ENNReal.mul_pos l.ne' r.ne'
  intro h
  rw [ae_iff] at h
  apply p.ne'
  refine measure_mono_null ?_ h
  intro v hv good
  have all : ∀ i, v i ∈ A := by
    intro i
    have t := hv i (mem_univ _)
    fin_cases i <;> exact t.2
  have x : v 0 < z := (hv 0 (mem_univ _)).1
  have y : z < v 1 := (hv 1 (mem_univ _)).1
  exact bad v all (x.trans y) (good all)

def AtomlessOn (E : Set ℝ) (f : ℝ → ℝ) (P : Event) : Prop :=
  ∀ (k : ℕ) (μ : Fin k → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] [∀ i, NoAtoms (μ i)],
    ∀ᵐ v ∂Measure.pi μ, (∀ i, v i ∈ E) → P k (f ∘ v)

def LebesgueOn (E : Set ℝ) (f : ℝ → ℝ) (P : Event) : Prop :=
  ∀ k : ℕ, ∀ᵐ v ∂volume.restrict {v : Fin k → ℝ | ∀ i, v i ∈ E}, P k (f ∘ v)

namespace Window
variable (W : Window U H J x)
include W

def Dependent (S : ℝ → ℝ → Prop) (P : Event) : Prop :=
  ∀ c d, c < d → Icc c d ⊆ W.removed S → ¬ P 2 ![W.q c,W.q d]

theorem pair_fails (dep : W.Dependent S P) {l r : ℝ} (sub : Icc l r ⊆ W.removed S)
    (inA : A ⊆ Ioo l r) (inside : A ⊆ E) [SigmaFinite μ] [NullSingletonClass μ]
    (hm : MeasurableSet A) (ha : 0 < μ A) :
    ¬ (∀ᵐ v ∂Measure.pi (fun _ : Fin 2 => μ), (∀ i, v i ∈ E) → P 2 (W.q ∘ v)) := by
  intro m
  refine pair_obstruction hm ha (fun v => (∀ i, v i ∈ E) → P 2 (W.q ∘ v)) ?_ ?_
  · intro v h hlt ok
    have b := dep _ _ hlt ((Icc_subset_Icc (inA (h 0)).1.le (inA (h 1)).2.le).trans sub)
    have e : W.q ∘ v = ![W.q (v 0),W.q (v 1)] := by
      funext i; fin_cases i <;> rfl
    rw [← e] at b
    exact b (ok (fun i => inside (h i)))
  · exact m.mono (fun _ h _ => h)

abbrev Boxes (S : ℝ → ℝ → Prop) :=
  {p : ℚ × ℚ // Icc (p.1:ℝ) (p.2:ℝ) ⊆ W.removed S}

def boxDomain (E : Set ℝ) (p : W.Boxes S) :=
  E ∩ Ioo (p.val.1:ℝ) (p.val.2:ℝ)

theorem box_cover (sub : E ⊆ W.band) :
    E \ W.G S ⊆ {h | ¬ ContinuousAt W.q h} ∪ ⋃ p : W.Boxes S, W.boxDomain E p := by
  rintro x ⟨hx,hn⟩
  by_cases c : ContinuousAt W.q x
  · have m : x ∈ W.removed S := by
      by_contra h
      exact hn ⟨sub hx,h,c⟩
    obtain ⟨a,b,ha,hb,ht,hs⟩ := m
    obtain ⟨l,al,lx⟩ := exists_rat_btwn ht.1
    obtain ⟨r,xr,rb⟩ := exists_rat_btwn ht.2
    have seg : Icc (l:ℝ) r ⊆ W.removed S := fun _ h =>
      ⟨a,b,ha,hb,⟨al.trans_le h.1,h.2.trans_lt rb⟩,hs⟩
    exact Or.inr (mem_iUnion.mpr ⟨⟨(l,r),seg⟩,hx,lx,xr⟩)
  · exact Or.inl c

theorem maximal_atomless (event : EventData W.T C P) (light : W.Light S C)
    (dep : W.Dependent S P) (meas : MeasurableSet E) (sub : E ⊆ W.band) :
    AtomlessOn E W.q P ↔ (E \ W.G S).Countable := by
  constructor
  · intro good
    have each : ∀ p : W.Boxes S, (W.boxDomain E p).Countable := by
      intro p
      by_contra large
      have hm : MeasurableSet (W.boxDomain E p) := meas.inter measurableSet_Ioo
      obtain ⟨ν,prob,diff,atom,m⟩ := supported_probability hm large
      exact W.pair_fails dep p.property inter_subset_right inter_subset_left hm
        (μ := ν) (zero_lt_one.trans_eq m.symm) (good 2 (fun _ => ν))
    exact (W.jump_countable.union (countable_iUnion each)).mono (W.box_cover sub)
  · intro loss k μ fin atom
    let _ : ∀ i, NullSingletonClass (μ i) := fun i => singleton_null_of_atomless (μ i)
    apply ae_event event meas W.q_measurable (fun _ _ => W.q_mem _) k μ
    intro i D cover
    apply measure_mono_null _ (measure_union_null (W.classes_null light (μ i) D cover)
      (loss.measure_zero (μ i)))
    rintro x ⟨hx,he⟩
    by_cases h : x ∈ W.G S
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨he,h⟩

theorem maximal_volume (event : EventData W.T C P) (light : W.Light S C)
    (dep : W.Dependent S P) (meas : MeasurableSet E) (sub : E ⊆ W.band) :
    LebesgueOn E W.q P ↔ volume (E \ W.G S) = 0 := by
  constructor
  · intro good
    have each : ∀ p : W.Boxes S, volume (W.boxDomain E p) = 0 := by
      intro p
      by_contra large
      have hm : MeasurableSet (W.boxDomain E p) := meas.inter measurableSet_Ioo
      have ok := good 2
      rw [ae_restrict_iff' (measurable_tuples meas _)] at ok
      exact W.pair_fails dep p.property inter_subset_right inter_subset_left hm
        (pos_of_ne_zero large) ok
    exact measure_mono_null (W.box_cover sub)
      (measure_union_null (W.jump_countable.measure_zero _) (measure_iUnion_null each))
  · intro loss
    apply volume_event event meas W.q_measurable (fun _ _ => W.q_mem _)
    intro D cover
    apply measure_mono_null _ (measure_union_null (W.classes_null light volume D cover) loss)
    rintro x ⟨hx,he⟩
    by_cases h : x ∈ W.G S
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨he,h⟩

end Window
end Crossings.Geometry
