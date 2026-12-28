module
public import Crossings.Finite.Grid
public import Crossings.Finite.Time

/-! Passing from independence of a limiting sample to a robust
finite count. The list B, all positions, and all movements are
allowed to vary with n. Only the format and tuple length are fixed. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry MeasureTheory
variable {k : ℕ} {U : Ultrafilter ℕ} {N x : ℕ → ℕ} {C : Format}
    {B : ℕ → Finset ℂ} {β a b : ℕ → ℝ}

abbrev size (N : ℕ → ℕ) : ℕ → ℝ := fun n => N n

abbrev scale (N : ℕ → ℕ) : ℕ → ℝ := fun n => N n / Real.log 2

abbrev cap (N : ℕ → ℕ) (β : ℕ → ℝ) : ℕ → ℝ := fun n => β n * N n

/-- Independence of both observations at a vector of varying dates.
The base fields for the two observations may be different. -/
structure Independent (U : Ultrafilter ℕ) (C : Format)
    (B : ℕ → Finset ℂ) (h : ℕ → ℝ) (x : ℕ → ℕ) (j : ℕ → Fin k → ℕ) : Prop where
  state : ∃ R : Subfield (Sky U), Allowed U R C.P B h ∧ AlgebraicIndependent R
    (fun i => up U fun n => states (shortcut (x n) ∘ j n) i)
  pair : ∃ R : Subfield (Sky U), Allowed U R ∅ B h ∧ AlgebraicIndependent R
    (fun i => up U fun n => pairs (shortcut (x n) ∘ j n) i)

/-- The sampling conclusion required at a given limiting vector.
In particular this includes sequences of times approaching a jump
from the left or right, provided their time limits agree. -/
def Samples (U : Ultrafilter ℕ) (C : Format) (B : ℕ → Finset ℂ)
    (β : ℕ → ℝ) (x N : ℕ → ℕ) (v : Fin k → ℝ) : Prop :=
  ∀ j : ℕ → Fin k → ℕ, (∀ᶠ n in (U : Filter ℕ), ∀ i, j n i ≤ N n) →
    (∀ i, Lim U (size N) (fun n => j n i) (v i)) →
    Independent U C B (cap N β) x j

theorem eventual_inj {α : Type*} {v : ℕ → Fin k → α}
    (h : ∀ i j, (∀ᶠ n in (U : Filter ℕ), v n i = v n j) → i=j) :
    ∀ᶠ n in (U : Filter ℕ), Injective (v n) := by
  have e : ∀ᶠ n in (U : Filter ℕ), ∀ i j, v n i = v n j → i = j := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases ij : i = j
    · exact Eventually.of_forall (fun _ _ => ij)
    have ne : ¬ ∀ᶠ n in (U : Filter ℕ), v n i = v n j := fun m => ij (h i j m)
    exact (not_eventually.mp ne).eventually.mono fun _ a b => (a b).elim
  exact e.mono fun _ a i j => a i j

theorem Independent.inj_pass {h : ℕ → ℝ} {j : ℕ → Fin k → ℕ}
    (ai : Independent U C B h x j) :
    ∀ᶠ n in (U : Filter ℕ), Injective (j n) ∧
      Pass C (B n) (h n) (shortcut (x n) ∘ j n) := by
  obtain ⟨R,ar,st⟩ := ai.state
  obtain ⟨S,as',pa⟩ := ai.pair
  refine Eventually.and (eventual_inj ?_) (Eventually.and ?_ ?_)
  · intro i l he
    apply st.injective
    apply up_eq.mpr
    filter_upwards [he] with n hn
    simp only [states,comp_apply,hn]
  · by_contra bad
    exact bad_transfer U R ar.coeff ar.primes ar.param
      ((not_eventually.mp bad).eventually.mono fun _ hn => not_not.mp hn) st
  · by_contra bad
    exact bad_transfer U S as'.coeff as'.primes as'.param
      ((not_eventually.mp bad).eventually.mono fun _ hn => not_not.mp hn) pa

theorem Samples.inj {v : Fin k → ℝ} (ai : Samples U C B β x N v)
    (W : Window U (size N) N x) (mem : ∀ i, v i ∈ Set.Icc 0 W.T) : Injective v := by
  have a := ai (fun n i => W.date (v i) n) (Eventually.of_forall fun n i => W.date_le _ _)
    (fun i => W.date_lim (mem i))
  obtain ⟨n,h,_⟩ := a.inj_pass.exists
  exact fun i j e => h (by simp only [e])

theorem Samples.robust (hk : 0 < k) {v : Fin k → ℝ} (ai : Samples U C B β x N v)
    {R : ℕ → ℕ → ℕ → Prop} {m : ℕ → Fin k → ℕ}
    (inj : ∀ᶠ n in (U : Filter ℕ), Injective (m n))
    (reach : ∀ i, ∀ j : ℕ → ℕ, (∀ᶠ n in (U : Filter ℕ), R n (m n i) (j n)) →
      (∀ᶠ n in (U : Filter ℕ), j n ≤ N n) ∧ Lim U (size N) j (v i)) :
    ∀ᶠ n in (U : Filter ℕ), Robust C (B n) (shortcut (x n)) (R n)
      (fun _ => β n * N n) (m n) := by
  by_contra bad
  have e : ∀ᶠ n in (U : Filter ℕ), ∃ j : Fin k → ℕ, (∀ i, R n (m n i) (j i)) ∧
      ¬ (Injective j ∧ Pass C (B n) (cap N β n) (shortcut (x n) ∘ j)) := by
    filter_upwards [(not_eventually.mp bad).eventually,inj] with n hn hi
    by_contra! e
    apply hn
    refine ⟨hi,fun j hj => ?_⟩
    obtain ⟨h1,h2⟩ := e j hj
    exact ⟨h1,fun _ h => h2.mono (Finset.Subset.refl _) (h ⟨0,hk⟩)⟩
  obtain ⟨j,hj⟩ := select_eventually e
  have all := fun i => reach i (fun n => j n i) (hj.mono fun _ a => a.1 i)
  have ai' := ai j (eventually_all.mpr fun i => (all i).1) fun i => (all i).2
  obtain ⟨_,a,b⟩ := (hj.and ai'.inj_pass).exists
  exact a.2 b

variable (W : Window U (size N) N x)
include W

theorem scale_grow : Tendsto (scale N) (U : Filter ℕ) atTop :=
  W.grow.atTop_div_const log_two_pos

theorem full_time : W.T = 1 := by
  refine tendsto_nhds_unique W.duration (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.grow_pos] with n hn
  exact (div_self hn.ne').symm

theorem cap_lim (tβ : Tendsto β (U : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n => cap N β n / size N n) U (𝓝 0) := by
  apply tβ.congr'
  filter_upwards [W.grow_pos] with n hn
  exact (mul_div_cancel_right₀ _ hn.ne').symm

theorem move_lim (tβ : Tendsto β (U : Filter ℕ) (𝓝 0))
    {i j : ℕ → ℕ} (h : ∀ᶠ n in (U : Filter ℕ), Moves (N n) (β n * N n) (i n) (j n)) :
    Tendsto (fun n => ((j n:ℝ)-i n)/size N n) U (𝓝 0) := by
  apply squeeze_zero_norm' _ (cap_lim W tβ)
  filter_upwards [h,W.grow_pos] with n hn g
  rw [Real.norm_eq_abs,abs_div,abs_of_pos g]
  exact div_le_div_of_nonneg_right hn.2 g.le

omit W in
theorem injective_lim {y : Fin k → ℝ} {m : ℕ → Fin k → ℕ}
    (inj : Injective y) {R : ℕ → ℝ}
    (lim : ∀ i, Lim U R (fun n => m n i) (y i)) :
    ∀ᶠ n in (U : Filter ℕ), Injective (m n) := by
  apply eventual_inj
  intro i j h
  apply inj
  refine tendsto_nhds_unique_of_eventuallyEq (lim i) (lim j) ?_
  filter_upwards [h] with n hn
  rw [hn]

theorem date_stable (hk : 0 < k) (tβ : Tendsto β (U : Filter ℕ) (𝓝 0))
    {v : Fin k → ℝ} (mem : ∀ i, v i ∈ Set.Ioo 0 W.T) (ai : Samples U C B β x N v)
    {m : ℕ → Fin k → ℕ} (lim : ∀ i, Lim U (size N) (fun n => m n i) (v i)) :
    ∀ᶠ n in (U : Filter ℕ), (∀ i, m n i ∈ Finset.range (N n)) ∧
      Dates C (B n) (shortcut (x n)) (N n) (fun _ => β n * N n) (m n) := by
  have h := ai.inj W (fun i => Set.Ioo_subset_Icc_self (mem i))
  refine Eventually.and (eventually_all.mpr (fun i => ?_))
    (ai.robust hk (injective_lim h lim) ?_)
  · exact (W.lim_lt (lim i) W.duration (mem i).2).mono fun _ hn => mem_range.mpr hn
  · intro i j hj
    refine ⟨hj.mono (fun _ hn => hn.1.le),?_⟩
    simpa only [Lim,zero_add,sub_div,sub_add_cancel] using (move_lim W tβ hj).add (lim i)

omit W in
theorem level_lim {h : ℝ} {m : ℕ → ℕ} (lim : Lim U (scale N) m h) :
    Tendsto (fun n => (m n:ℝ) * Real.log 2 / size N n) U (𝓝 h) := by
  simp only [Lim,scale,size,div_div_eq_mul_div] at lim ⊢
  exact lim

theorem level_stable_aux (tβ : Tendsto β (U : Filter ℕ) (𝓝 0)) {h : ℝ}
    (mem : h ∈ W.band) (c : ContinuousAt W.q h) {m j : ℕ → ℕ}
    (lim : Lim U (scale N) m h)
    (hj : ∀ᶠ n in (U : Filter ℕ), Reaches (x n) (N n) (β n * N n) (m n) (j n)) :
    (∀ᶠ n in (U : Filter ℕ), j n ≤ N n) ∧ Lim U (size N) j (W.q h) := by
  apply (W.robust_iff mem c j).mp
  obtain ⟨i,hi⟩ := select_eventually hj
  refine ⟨fun n => (m n - β n * N n)*Real.log 2,fun n => (m n + β n * N n)*Real.log 2,i,
    ?_,?_,hi.mono (fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1.le⟩),move_lim W tβ (hi.mono
      fun _ hn => hn.2.2)⟩
  · simpa only [cap,sub_mul,sub_div,mul_div_right_comm _ (Real.log 2),zero_mul,sub_zero]
      using (level_lim lim).sub ((cap_lim W tβ).mul_const (Real.log 2))
  · simpa only [cap,add_mul,add_div,mul_div_right_comm _ (Real.log 2),zero_mul,add_zero]
      using (level_lim lim).add ((cap_lim W tβ).mul_const (Real.log 2))


abbrev Ends (U : Ultrafilter ℕ) (N : ℕ → ℕ) (a : ℕ → ℝ) (A : ℝ) :=
  Tendsto (fun n => a n * Real.log 2 / size N n) (U : Filter ℕ) (𝓝 A)

theorem level_inside {A D h : ℝ} (lo : Ends U N a A) (hi : Ends U N b D)
    (tβ : Tendsto β (U : Filter ℕ) (𝓝 0)) (mem : h ∈ Set.Ioo A D)
    {m : ℕ → ℕ} (lim : Lim U (scale N) m h) :
    ∀ᶠ n in (U : Filter ℕ), m n ∈ levels (a n) (b n) ∧
      a n < m n - β n * N n ∧ m n + β n * N n < b n := by
  have l := level_lim lim
  have e : Tendsto (fun n => cap N β n * Real.log 2 / size N n) U (𝓝 0) := by
    simpa only [mul_div_right_comm _ (Real.log 2),zero_mul] using
      (cap_lim W tβ).mul_const (Real.log 2)
  have l' : Ends U N (fun n => m n - β n * N n) h := by
    simpa only [Ends,cap,sub_mul,sub_div,sub_zero] using l.sub e
  have u' : Ends U N (fun n => m n + β n * N n) h := by
    simpa only [Ends,cap,add_mul,add_div,add_zero] using l.add e
  filter_upwards [lo.eventually_lt l mem.1,l.eventually_lt hi mem.2,
    lo.eventually_lt l' mem.1,u'.eventually_lt hi mem.2,W.grow_pos] with n p q r s g
  have cmp {c d : ℝ} (le : c * Real.log 2 / size N n < d * Real.log 2 / size N n) :
      c < d := (mul_lt_mul_iff_left₀ log_two_pos).mp ((div_lt_div_iff_of_pos_right g).mp le)
  exact ⟨mem_levels.mpr ⟨cmp p,cmp q⟩,cmp r,cmp s⟩

theorem level_stable (hk : 0 < k) {A D : ℝ} (lo : Ends U N a A) (hi : Ends U N b D)
    (tβ : Tendsto β (U : Filter ℕ) (𝓝 0)) {v : Fin k → ℝ}
    (mem : ∀ i, v i ∈ Set.Ioo A D ∧ v i ∈ W.band ∧ ContinuousAt W.q (v i))
    (ai : Samples U C B β x N (W.q ∘ v)) {m : ℕ → Fin k → ℕ}
    (lim : ∀ i, Lim U (scale N) (fun n => m n i) (v i)) :
    ∀ᶠ n in (U : Filter ℕ), (∀ i, m n i ∈ levels (a n) (b n)) ∧
      Levels C (B n) (x n) (N n) (a n) (b n) (β n) (m n) := by
  have inj : Injective v := (ai.inj W (fun _ => W.q_mem _)).of_comp
  have h := eventually_all.mpr fun i => level_inside W lo hi tβ (mem i).1 (lim i)
  have r := ai.robust hk (R:=fun n => Reaches (x n) (N n) (β n * N n))
    (injective_lim inj lim)
    (fun i _ => level_stable_aux W tβ (mem i).2.1 (mem i).2.2 (lim i))
  filter_upwards [h,r] with n hn hr
  exact ⟨fun i => (hn i).1,fun i => (hn i).2,hr⟩

theorem date_lower (hk : 0 < k) (tβ : Tendsto β (U : Filter ℕ) (𝓝 0))
    {S : Set ℝ} (ms : MeasurableSet S) (sub : S ⊆ Set.Ioo 0 W.T)
    (ai : ∀ᵐ v ∂volume, v ∈ cube k S → Samples U C B β x N v)
    {r : ℝ} (lt : r < volume.real S ^ k) :
    ∀ᶠ n in (U : Filter ℕ), r < dateCount k C (B n) (x n) (N n) (β n) / (N n:ℝ)^k := by
  refine grid_number (D:=fun n => Finset.range (N n))
    (P:=fun n => Dates C (B n) (shortcut (x n)) (N n) (fun _ => β n * N n))
    W.grow ms (measure_ne_top_of_subset sub (by simp [Real.volume_Ioo])) (fun _ a' => (sub a').1.le) ?_ lt
  filter_upwards [ai] with v hv
  exact fun m _ => date_stable W hk tβ (fun i => sub (m i)) (hv m)

theorem level_lower (hk : 0 < k) {A D : ℝ} (lo : Ends U N a A) (hi : Ends U N b D)
    (tβ : Tendsto β (U : Filter ℕ) (𝓝 0)) {S : Set ℝ}
    (ms : MeasurableSet S)
    (sub : ∀ y ∈ S, y ∈ Set.Ioo A D ∧ y ∈ W.band ∧ ContinuousAt W.q y)
    (ai : ∀ᵐ v ∂volume, v ∈ cube k S → Samples U C B β x N (W.q ∘ v))
    {r : ℝ} (lt : r < (volume.real S / Real.log 2) ^ k) :
    ∀ᶠ n in (U : Filter ℕ),
      r < levelCount k C (B n) (x n) (N n) (a n) (b n) (β n) / (N n:ℝ)^k := by
  rw [div_pow,lt_div_iff₀ (pow_pos log_two_pos _)] at lt
  have t := grid_number (D:=fun n => levels (a n) (b n))
    (P:=fun n => Levels C (B n) (x n) (N n) (a n) (b n) (β n))
    (scale_grow W) ms
    (measure_ne_top_of_subset (show S ⊆ Set.Ioo A D from fun y hy => (sub y hy).1)
      (by simp [Real.volume_Ioo]))
    (fun y hy => (W.band_pos (sub y hy).2.1).le) (by
      filter_upwards [ai] with v hv
      exact fun m _ => level_stable W hk lo hi tβ (fun i => sub _ (m i)) (hv m)) lt
  filter_upwards [t] with n hn
  apply (mul_lt_mul_iff_left₀ (pow_pos log_two_pos k)).mp
  simpa only [levelCount,scale,div_pow,div_div_eq_mul_div,mul_div_right_comm] using hn


end Finite
end Crossings
