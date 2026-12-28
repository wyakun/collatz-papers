module
public import Crossings.Geometry.Strict
public import Crossings.Geometry.Time
public import Crossings.Geometry.Maximal
public import Crossings.Geometry.Families
public import Crossings.Geometry.Intercept

/-! The geometric conclusions of Theorem 4.1, its discounted refinement and Corollary 4.4. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}


namespace Window
variable (W : Window U H J x)
variable {S C : ℝ → ℝ → Prop} {P : Event} {ε : ℝ}

/-- The level and time sample have a common normalized time for each
admissible choice of dates. The event at that time can thus be read
using every permitted representative at once. -/
theorem event_for_dates {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i ∈ W.G S)
    (good : P k (W.q ∘ v)) {I : Fin k → ℕ → ℕ} (adm : ∀ i, W.RobustDate (v i) (I i))
    {t : Fin k → ℝ} (lim : ∀ i, Lim U H (I i) (t i)) : P k t := by
  have eq : t = W.q ∘ v := by
    funext i
    exact tendsto_nhds_unique (lim i)
      (((W.robust_iff (hv i).1 (hv i).2.2 _).mp (adm i)).2)
  exact eq.symm ▸ good

/-- The conclusions for a fixed list of parameters, with P the joint
independence event on normalized times. -/
structure LastCrossings (S : ℝ → ℝ → Prop) (P : Event) : Prop where
  measurable : MeasurableSet (W.G S)
  cutoff : ∀ h ∈ W.band, W.p (W.q h) = h
  ordered : StrictMonoOn W.q W.band
  gain : ∀ a b, W.h₀ ≤ a → a < b → b ≤ W.θ →
    b/gamma - a + Real.log 2 * W.cap S a b ≤ volume.real (W.G S ∩ Ioo a b)
  strict : ∀ a, W.h₀ ≤ a → ∀ᵐ b ∂volume.restrict (Ioo a W.θ),
    b/gamma - a < volume.real (W.G S ∩ Ioo a b)
  equality : W.h₀ = 0 → ∀ b, 0 < b → b ≤ W.θ → volume.real (W.G S ∩ Ioo 0 b) = b/gamma →
    volume.real (W.removed S ∩ Ioo 0 b) = (1-1/gamma)*b ∧
      ∀ c d, c ≤ d → Icc c d ⊆ W.removed S ∩ Ioo 0 b → W.e c d = 0
  range_gain : ∀ a b, W.h₀ ≤ a → a < b → b ≤ W.θ →
    (volume.real (W.q '' Ioo a b) - a / Real.log 2)/gamma ≤
      volume.real (W.q '' (W.G S ∩ Ioo a b))
  leb : LebesgueOn (W.G S) W.q P
  diffuse : AtomlessOn (W.G S) W.q P
  cantor : ∀ V, MeasurableSet V → ¬ (W.G S ∩ V).Countable →
    ∃ K ⊆ W.G S ∩ V, IsCantor K ∧ IsCantor (W.q '' K) ∧ AllDistinct K W.q P
  stable : ∀ h ∈ W.G S, ∀ i, W.RobustDate h i ↔
    (∀ᶠ n in (U : Filter ℕ), i n ≤ J n) ∧ Lim U H i (W.q h)
  simultaneous : ∀ k (v : Fin k → ℝ), (∀ i, v i ∈ W.G S) → P k (W.q ∘ v) →
    ∀ I : Fin k → ℕ → ℕ, (∀ i, W.RobustDate (v i) (I i)) →
    ∀ t, (∀ i, Lim U H (I i) (t i)) → P k t
  dependent : W.Dependent S P
  maximal : ∀ E ⊆ W.band, MeasurableSet E →
    (AtomlessOn E W.q P ↔ (E \ W.G S).Countable) ∧
    (LebesgueOn E W.q P ↔ volume (E \ W.G S) = 0)

/-- Arithmetic enters only via the simultaneous time estimate, the
shadow and class identifications, and the event data. -/
theorem last_crossings (budget : Budget W.p W.T C W.p)
    (link : W.Link S C) (event : EventData W.T C P) (light : W.Light S C)
    (dep : W.Dependent S P) : W.LastCrossings S P := by
  have cost := W.levelCost budget link
  exact {
    measurable := W.G_measurable S
    cutoff := fun _ h => W.p_q h
    ordered := W.q_strict
    gain := fun _ _ l m r => by simpa only [sub_zero] using W.level_gain cost l m r
    strict := fun _ l => by simpa only [sub_zero] using W.strict_gain cost l
    equality := fun z _ p h eq => W.equality_conditions cost z p h eq
    range_gain := fun _ _ l m r => by simpa only [sub_zero] using W.range_gain cost l m r
    leb := W.level_sample event light
    diffuse := fun k μ _ _ => W.atomless_sample event light k μ
    cantor := fun _ m l => W.level_cantor event light m l
    stable := fun _ h => W.robust_iff h.1 h.2.2
    simultaneous := fun _ _ h g _ a _ l => W.event_for_dates h g a l
    dependent := dep
    maximal := fun _ s m => ⟨W.maximal_atomless event light dep m s,
      W.maximal_volume event light dep m s⟩
  }

structure RefinedCrossings (S : ℝ → ℝ → Prop) : Prop where
  gain : ∀ b, W.h₀ < b → b ≤ W.θ →
    (b-W.h₀)/gamma + Real.log 2 * W.cap S W.h₀ b ≤ volume.real (W.G S ∩ Ioo W.h₀ b)
  strict : ∀ᵐ b ∂volume.restrict (Ioo W.h₀ W.θ),
    (b-W.h₀)/gamma < volume.real (W.G S ∩ Ioo W.h₀ b)
  range_gain : ∀ b, W.h₀ < b → b ≤ W.θ →
    volume.real (W.q '' Ioo W.h₀ b) / gamma ≤ volume.real (W.q '' (W.G S ∩ Ioo W.h₀ b))

theorem refined_crossings {z : ℝ → ℝ} (budget : Budget W.p W.T C z)
    (link : W.Link S C) (pos : 0 < W.h₀) (zero : z 0 = 0) : W.RefinedCrossings S := by
  have cost := W.levelCost_discount budget link pos zero
  exact {
    gain := fun _ m r => by
      simpa only [sub_self,sub_zero] using W.level_gain cost le_rfl m r
    strict := by simpa only [sub_self,sub_zero] using W.strict_gain cost le_rfl
    range_gain := fun _ m r => by
      simpa only [sub_self,zero_div,sub_zero] using W.range_gain cost le_rfl m r
  }

/-- The set of admissible times depends on the relation C, independently
of which countable parameter list is used to define P. -/
structure TimeCrossings (C : ℝ → ℝ → Prop) (P : Event) (ε : ℝ) : Prop where
  inside : times W.T C ⊆ Ioo 0 1
  measurable : MeasurableSet (times W.T C)
  size : ε/gamma ≤ volume.real (times W.T C)
  leb : LebesgueOn (times W.T C) id P
  cantor : ∃ K ⊆ times W.T C, IsCantor K ∧ AllDistinct K id P

theorem time_crossings (budget : Budget W.p W.T C W.p)
    (classes : TimeClasses W.T C) (event : EventData W.T C P)
    (duration : W.T = 1) (init : W.p₀ ≤ (1-ε)*Real.log 2)
    (terminal : ε*Real.log 2 ≤ W.θ) (epsPos : 0 < ε) :
    W.TimeCrossings C P ε := by
  have bound := W.times_measure budget classes duration init terminal
  exact {
    inside := by simpa only [duration] using times_subset W.T C
    measurable := classes.times_measurable
    size := bound
    leb := time_sample event classes
    cantor := time_cantor event classes
      ((div_pos epsPos (zero_lt_one.trans gamma_range.1)).trans_le bound)
  }

end Window
end Crossings.Geometry
