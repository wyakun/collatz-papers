module
public import Crossings.Finite.Observation
public import Crossings.Finite.Lift
public import Mathlib.MeasureTheory.Measure.Regular

/-! A compact approximation lemma for moving grids. No regularity
is assumed of the finite tests, even as functions of the parameters.
Each level cell has volume equal to the inverse grid density. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open MeasureTheory
variable {k : ℕ} {U : Ultrafilter ℕ} {R : ℕ → ℝ}

theorem compact_tendsto {α : Type*} [TopologicalSpace α] {K : Set α} {f : ℕ → α}
    (c : IsCompact K) (mem : ∀ᶠ n in (U : Filter ℕ), f n ∈ K) :
    ∃ y ∈ K, Tendsto f (U : Filter ℕ) (𝓝 y) := by
  obtain ⟨y,hy,le⟩ := isCompact_iff_ultrafilter_le_nhds.mp c (Ultrafilter.map f U)
    (by rw [Ultrafilter.coe_map,le_principal_iff]; exact mem)
  exact ⟨y,hy,by rw [Ultrafilter.coe_map] at le; exact le⟩

theorem compact_uniform {α : Type*} [TopologicalSpace α] {K : Set α}
    (c : IsCompact K) {P : ℕ → α → Prop}
    (h : ∀ y ∈ K, ∀ f : ℕ → α, (∀ᶠ n in (U : Filter ℕ), f n ∈ K) →
      Tendsto f (U : Filter ℕ) (𝓝 y) → ∀ᶠ n in (U : Filter ℕ), P n (f n)) :
    ∀ᶠ n in (U : Filter ℕ), ∀ y ∈ K, P n y := by
  by_contra bad
  have e : ∀ᶠ n in (U : Filter ℕ), ∃ y ∈ K, ¬ P n y := by
    filter_upwards [(not_eventually.mp bad).eventually] with n hn
    simpa using hn
  obtain ⟨f,hf⟩ := select_eventually e
  have fm := hf.mono fun n hn => hn.1
  obtain ⟨y,hy,t⟩ := compact_tendsto c fm
  obtain ⟨n,a,b⟩ := (hf.and (h y hy f fm t)).exists
  exact a.2 b

theorem compact_for_ae {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} [Measure.InnerRegularCompactLTTop μ] [IsFiniteMeasureOnCompacts μ]
    {S : Set α} (meas : MeasurableSet S) (fin : μ S ≠ ⊤)
    {P : α → Prop} (ae : ∀ᵐ x ∂μ, x ∈ S → P x) {r : ℝ}
    (pos : 0 ≤ r) (lt : r < μ.real S) :
    ∃ K ⊆ S, IsCompact K ∧ r < μ.real K ∧ ∀ x ∈ K, P x := by
  obtain ⟨Z,hz,mz,nz⟩ := exists_measurable_superset_of_null (ae_iff.mp ae)
  have h : ENNReal.ofReal r < μ (S \ Z) := by
    rw [measure_sdiff_null nz]
    exact (ENNReal.ofReal_lt_iff_lt_toReal pos fin).mpr lt
  obtain ⟨K,hK,c,ltK⟩ := (meas.diff mz).exists_lt_isCompact_of_ne_top
    (μ:=μ) (by rw [measure_sdiff_null nz]; exact fin) h
  refine ⟨K,fun x hx => (hK hx).1,c,
    (ENNReal.ofReal_lt_iff_lt_toReal pos c.measure_lt_top.ne).mp ltK, ?_⟩
  intro x hx
  by_contra bad
  exact (hK hx).2 (hz (fun f => bad (f (hK hx).1)))

theorem floor_limit {f : ℕ → ℝ} {x : ℝ} (grow : Tendsto R (U : Filter ℕ) atTop)
    (t : Tendsto f U (𝓝 x)) (h : ∀ᶠ n in (U : Filter ℕ), 0 ≤ f n) :
    Tendsto (fun n => (⌊f n * R n⌋₊:ℝ) / R n) U (𝓝 x) := by
  have lo : Tendsto (fun n => f n - (R n)⁻¹) U (𝓝 x) := by
    simpa using t.sub grow.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo t ?_ ?_
  · filter_upwards [grow.eventually (eventually_gt_atTop 0)] with n hn
    rw [le_div_iff₀ hn,sub_mul,inv_mul_cancel₀ hn.ne']
    linarith [Nat.lt_floor_add_one (f n * R n)]
  · filter_upwards [grow.eventually (eventually_gt_atTop 0), h] with n hn hf
    exact (div_le_iff₀ hn).mpr (Nat.floor_le (mul_nonneg hf hn.le))

def cell (r : ℝ) (m : Fin k → ℕ) : Set (Fin k → ℝ) :=
  Set.Icc (fun i => (m i:ℝ)/r) (fun i => ((m i:ℝ)+1)/r)

theorem cell_mass {r : ℝ} (hr : 0 < r) (m : Fin k → ℕ) :
    volume.real (cell r m) = 1/r^k := by
  have aux : (fun i => (m i:ℝ)/r) ≤ (fun i => ((m i:ℝ)+1)/r) :=
    fun i => div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le
  unfold cell Measure.real
  rw [Real.volume_Icc_pi_toReal aux]
  simp [← sub_div]

theorem cell_cover {r : ℝ} (hr : 0 < r) {K : Set (Fin k → ℝ)}
    (pos : ∀ v ∈ K, ∀ i, 0 ≤ v i)
    (T : Finset (Fin k → ℕ)) (good : ∀ v ∈ K, (fun i => ⌊v i * r⌋₊) ∈ T) :
    volume.real K ≤ T.card / r^k := by
  have cov : K ⊆ ⋃ m ∈ T, cell r m := by
    intro v hv
    refine Set.mem_iUnion₂.mpr ⟨_,good v hv,?_,?_⟩
    · exact fun i => (div_le_iff₀ hr).mpr (Nat.floor_le (mul_nonneg (pos v hv i) hr.le))
    · exact fun i => (le_div_iff₀ hr).mpr (Nat.lt_floor_add_one _).le
  have comp : IsCompact (⋃ m ∈ T, cell r m) :=
    T.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_Icc)
  calc
    _ ≤ _ := measureReal_mono cov comp.measure_lt_top.ne
    _ ≤ _ := measureReal_biUnion_finset_le T (cell r)
    _ = _ := by simp [cell_mass hr,div_eq_mul_inv]

theorem grid_compact (grow : Tendsto R (U : Filter ℕ) atTop)
    {K : Set (Fin k → ℝ)} (c : IsCompact K) (pos : ∀ v ∈ K, ∀ i, 0 ≤ v i)
    {T : ℕ → Finset (Fin k → ℕ)}
    (stable : ∀ v ∈ K, ∀ m : ℕ → Fin k → ℕ, (∀ i, Geometry.Lim U R (fun n => m n i) (v i)) →
      ∀ᶠ n in (U : Filter ℕ), m n ∈ T n) :
    ∀ᶠ n in (U : Filter ℕ), volume.real K ≤ (T n).card / R n ^ k := by
  have e : ∀ᶠ n in (U : Filter ℕ), ∀ v ∈ K, (fun i => ⌊v i * R n⌋₊) ∈ T n := by
    apply compact_uniform c
    intro y hy f hf t
    exact stable y hy (fun n i => ⌊f n i * R n⌋₊) (fun i =>
      floor_limit grow (tendsto_pi_nhds.mp t i) (hf.mono fun n hn => pos _ hn i))
  filter_upwards [e,grow.eventually (eventually_gt_atTop 0)] with n hn hp
  exact cell_cover hp pos _ hn

def cube (k : ℕ) (S : Set ℝ) : Set (Fin k → ℝ) := {v | ∀ i, v i ∈ S}

theorem cube_eq (k : ℕ) (S : Set ℝ) :
    cube k S = Set.univ.pi (fun _ => S) := by ext; simp [cube]

theorem cube_mass (k : ℕ) (S : Set ℝ) :
    volume.real (cube k S) = volume.real S ^ k := by
  rw [cube_eq,Measure.real,volume_pi_pi,ENNReal.toReal_prod]
  simp [Measure.real]

theorem cube_measurable {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    MeasurableSet (cube k S) := by
  rw [cube_eq]
  exact MeasurableSet.univ_pi fun _ => hS

theorem cube_finite {S : Set ℝ} (fin : volume S ≠ ⊤) (k : ℕ) :
    volume (cube k S) ≠ ⊤ := by
  rw [cube_eq,volume_pi_pi]
  exact ENNReal.prod_ne_top (fun _ _ => fin)

theorem grid_ae (grow : Tendsto R (U : Filter ℕ) atTop)
    {S : Set ℝ} (ms : MeasurableSet S) (fin : volume S ≠ ⊤) (pos : ∀ y ∈ S, 0 ≤ y)
    {T : ℕ → Finset (Fin k → ℕ)}
    (stable : ∀ᵐ v ∂volume, v ∈ cube k S → ∀ m : ℕ → Fin k → ℕ,
      (∀ i, Geometry.Lim U R (fun n => m n i) (v i)) →
      ∀ᶠ n in (U : Filter ℕ), m n ∈ T n)
    {r : ℝ} (lt : r < volume.real S ^ k) :
    ∀ᶠ n in (U : Filter ℕ), r < (T n).card / R n ^ k := by
  by_cases hr : r < 0
  · filter_upwards [grow.eventually (eventually_gt_atTop 0)] with n hn
    exact hr.trans_le (by positivity)
  rw [← cube_mass] at lt
  obtain ⟨K,hK,c,l,h⟩ := compact_for_ae (cube_measurable ms k) (cube_finite fin k)
    stable (le_of_not_gt hr) lt
  exact (grid_compact grow c (fun _ hv i => pos _ (hK hv i)) h).mono
    (fun _ a => l.trans_le a)


theorem grid_one (grow : Tendsto R (U : Filter ℕ) atTop)
    {S : Set ℝ} (ms : MeasurableSet S) (fin : volume S ≠ ⊤) (pos : ∀ y ∈ S, 0 ≤ y)
    {T : ℕ → Finset ℕ}
    (stable : ∀ y ∈ S, ∀ m : ℕ → ℕ, Geometry.Lim U R m y →
      ∀ᶠ n in (U : Filter ℕ), m n ∈ T n)
    {r : ℝ} (lt : r < volume.real S) :
    ∀ᶠ n in (U : Filter ℕ), r < (T n).card / R n := by
  have h := grid_ae (k:=1) (T:=fun n => tuples 1 (T n)) grow ms fin pos
    (Eventually.of_forall fun v hv m hm => by
      simp only [mem_tuples]
      exact eventually_all.mpr fun i => stable _ (hv i) _ (hm i))
    (r:=r) (by simpa using lt)
  simpa using h

theorem grid_number (grow : Tendsto R (U : Filter ℕ) atTop)
    {S : Set ℝ} (ms : MeasurableSet S) (fin : volume S ≠ ⊤) (pos : ∀ y ∈ S, 0 ≤ y)
    {D : ℕ → Finset ℕ} {P : ℕ → (Fin k → ℕ) → Prop}
    (stable : ∀ᵐ v ∂volume, v ∈ cube k S → ∀ m : ℕ → Fin k → ℕ,
      (∀ i, Geometry.Lim U R (fun n => m n i) (v i)) →
      ∀ᶠ n in (U : Filter ℕ), (∀ i, m n i ∈ D n) ∧ P n (m n))
    {r : ℝ} (lt : r < volume.real S ^ k) :
    ∀ᶠ n in (U : Filter ℕ), r < number k (D n) (P n) / R n ^ k := by
  apply grid_ae (T:=fun n => (tuples k (D n)).filter (P n)) grow ms fin pos _ lt
  simpa only [mem_filter,mem_tuples] using stable


end Finite
end Crossings
