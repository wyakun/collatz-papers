module
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic.Positivity

/-! Compact transfer for Theorems 1.1 and 6.1. A grid carries its normalized
counting measure. Off the grid all points can be declared successful. -/
@[expose] public section
namespace Crossings
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical

/-- The diagonal stays in the original filter. No nesting of the witness
sets for different precisions is needed. -/
theorem diagonal {U : Filter ℕ} (inf : U ≤ atTop) (p : ℕ → ℕ → Prop)
    (h : ∀ k, ∀ᶠ n in U, p n k) :
    ∃ d : ℕ → ℕ, Tendsto d U atTop ∧ ∀ᶠ n in U, p n (d n) := by
  refine ⟨fun n => Nat.findGreatest (p n) n, tendsto_atTop.2 ?_, ?_⟩
  · intro k
    filter_upwards [h k,(eventually_ge_atTop k).filter_mono inf] with n hn ge
    exact Nat.le_findGreatest ge hn
  · exact (h 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le n) hn

variable {U : Ultrafilter ℕ} {X : Type*} [PseudoMetricSpace X]

/-- A failure arbitrarily close to x would give a failing sequence
convergent to x along U. -/
theorem uniform_ball (inf : (U : Filter ℕ) ≤ atTop) (S : ℕ → Set X) (x : X)
    (good : ∀ f : ℕ → X, Tendsto f U (𝓝 x) → ∀ᶠ n in (U : Filter ℕ), f n ∈ S n) :
    ∃ r > 0, ∀ᶠ n in (U : Filter ℕ), Metric.ball x r ⊆ S n := by
  by_contra no
  let p := fun n k : ℕ => ∃ y, dist y x < 1/((k:ℝ)+1) ∧ y ∉ S n
  have h (k) : ∀ᶠ n in (U : Filter ℕ), p n k := by
    have fail : ¬∀ᶠ n in (U : Filter ℕ), Metric.ball x (1/((k:ℝ)+1)) ⊆ S n :=
      fun hh => no ⟨_,by positivity,hh⟩
    exact (not_eventually.mp fail).eventually.mono fun n hn => not_subset.mp hn
  obtain ⟨d,hd,hp⟩ := diagonal inf p h
  let f := fun n => if h : p n (d n) then h.choose else x
  have spec : ∀ᶠ n in (U : Filter ℕ), dist (f n) x < 1/((d n:ℝ)+1) ∧ f n ∉ S n := by
    filter_upwards [hp] with n hn
    simp only [f,dite_eq_left hn]
    exact hn.choose_spec
  have lim : Tendsto f U (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε pos
    have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hd
    exact (spec.and (t.eventually (gt_mem_nhds pos))).mono fun _ h => h.1.1.trans h.2
  obtain ⟨_,a,b⟩ := ((good f lim).and spec).exists
  exact b.2 a

variable [MeasurableSpace X] {μ : Measure X} [Measure.InnerRegular μ]
  {grid : ℕ → Measure X}

/-- The only grid assumption is the open-set lower bound. It suffices
even if the successful points and grids vary with the sequence index. -/
theorem compact_transfer (inf : (U : Filter ℕ) ≤ atTop)
    (opens : ∀ G, IsOpen G → ∀ r : ℝ≥0∞, r < μ G →
      ∀ᶠ n in (U : Filter ℕ), r < grid n G)
    {E : Set X} (meas : MeasurableSet E) (S : ℕ → Set X)
    (good : ∀ x ∈ E, ∀ f : ℕ → X, Tendsto f U (𝓝 x) →
      ∀ᶠ n in (U : Filter ℕ), f n ∈ S n)
    {r : ℝ≥0∞} (lt : r < μ E) :
    ∀ᶠ n in (U : Filter ℕ), r < grid n (S n) := by
  obtain ⟨K,sub,ck,big⟩ := meas.exists_lt_isCompact lt
  choose δ pos ball using fun x : K => uniform_ball inf S x (good x (sub x.property))
  let G : K → Set X := fun x => Metric.ball x.val (δ x)
  obtain ⟨t,ht⟩ := ck.elim_finite_subcover G (fun _ => Metric.isOpen_ball)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩, Metric.mem_ball_self (pos _)⟩)
  have op : IsOpen (⋃ x ∈ t, G x) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have all : ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ t, G x ⊆ S n :=
    t.finite_toSet.eventually_all.mpr (fun x _ => ball x)
  filter_upwards [all, opens _ op r (big.trans_le (measure_mono ht))] with n hn hc
  exact hc.trans_le (measure_mono (iUnion₂_subset hn))

/-- The coefficient tolerance can be made uniform over arbitrary parameter
values. For each adverse sequence the full-measure set E may change. -/
theorem uniform_transfer {B : Type*} [Nonempty B] (inf : (U : Filter ℕ) ≤ atTop)
    (opens : ∀ G, IsOpen G → ∀ r : ℝ≥0∞, r < μ G →
      ∀ᶠ n in (U : Filter ℕ), r < grid n G)
    (S : ℕ → ℕ → B → Set X) (r : ℝ≥0∞)
    (test : ∀ d : ℕ → ℕ, Tendsto d U atTop → ∀ b : ℕ → B,
      ∃ E, MeasurableSet E ∧ r < μ E ∧ ∀ x ∈ E, ∀ f : ℕ → X, Tendsto f U (𝓝 x) →
        ∀ᶠ n in (U : Filter ℕ), f n ∈ S n (d n) (b n)) :
    ∃ k, ∀ᶠ n in (U : Filter ℕ), ∀ b, r < grid n (S n k b) := by
  by_contra no
  let p := fun n k => ∃ b, ¬ r < grid n (S n k b)
  have h (k) : ∀ᶠ n in (U : Filter ℕ), p n k := by
    have fail : ¬∀ᶠ n in (U : Filter ℕ), ∀ b, r < grid n (S n k b) :=
      fun h => no ⟨k,h⟩
    exact (not_eventually.mp fail).eventually.mono fun _ hn => not_forall.mp hn
  obtain ⟨d,hd,hp⟩ := diagonal inf p h
  let b : ℕ → B := fun n => if h : p n (d n) then h.choose else Classical.arbitrary _
  obtain ⟨E,hm,hr,hg⟩ := test d hd b
  have high := compact_transfer inf opens hm (fun n => S n (d n) (b n)) hg hr
  obtain ⟨n,h1,h2⟩ := (high.and hp).exists
  rw [show b n = h2.choose from dite_eq_left h2] at h1
  exact h2.choose_spec h1
end Crossings
