module
public import Crossings.Tail.Grid
public import Crossings.Applications.Last
public import Crossings.PrescriptionBridge.Initial
public import Crossings.Finite.Minimax

/-! The one-parameter limit for an initial segment in §6.4.
The two global inputs only enter through the lower bound. -/
@[expose] public section
noncomputable section
namespace Crossings.Tail
open Crossings.Finite Filter External Geometry
open scoped Classical Topology
open Crossings.PrescriptionBridge (Initial duration_grow initial_segment)

variable (st : Schlickewei)
  (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)
  {x : ℕ → ℕ} {l m k : ℕ} {z : ℝ} {C : Format} {β : ℕ → ℝ}


theorem unit_list (mode : Mode) (k : ℕ) (C : Format) (y N : ℕ) (a b ε : ℝ) :
    mode.count k C y N a b ε {1} = mode.count k C y N a b ε ∅ := by
  cases mode <;> simp only [Mode.count,levelCount,exactCount] <;> congr 1 <;>
    funext v <;> simp [Levels,Exact,Robust,StateLevels,Pass,Bad,Test.admits]

/-- The minimum over lists of length at most one is attained with
exactly one shared parameter. An empty list can be padded by the unit. -/
theorem one_shared (mode : Mode) (k : ℕ) (C : Format) (y N : ℕ) (a b ε : ℝ) :
    IsLeast (Set.range (fun t : ℂ => mode.count k C y N a b ε {t}))
      (best 1 (mode.count k C y N a b ε)) := by
  constructor
  · obtain ⟨B,hB,e⟩ := best_attained 1 (mode.count k C y N a b ε)
    rcases hB.eq_or_lt with eq|lt
    · obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp eq
      exact ⟨t,e⟩
    · rw [Finset.card_eq_zero.mp (show B.card = 0 by omega)] at e
      exact ⟨1,(unit_list mode k C y N a b ε).trans e⟩
  · rintro _ ⟨t,rfl⟩
    exact best_le _ (by simp)

include st np
section
variable (hx : Initial x l m z)
include hx

theorem inner_lower (mode : Mode) (hk : 0 < k) (C : Format)
    {U : Ultrafilter ℕ} (cof : (U : Filter ℕ) ≤ atTop) :
    (z*velocity l m)^k ≤ mode.inner U k C x (duration l) (low x l) (high x l) 1 := by
  obtain ⟨W⟩ := hx.window U cof
  have band := (eventually_band hx).filter_mono cof
  have h := mode.inner_lower W band (bit_min_lim W) (bit_end_lim W) k hk C W.Shadow
    (s:=1) (by
      intro β B hp tb hb
      exact (W.limitLaw st np).levels hk (Eventually.of_forall hb) (Eventually.of_forall hp) tb)
  have eq : W.G W.Shadow ∩ Set.Ioo W.h₀ W.θ = W.G W.Shadow :=
    Set.inter_eq_self_of_subset_left fun _ h => h.1
  rw [eq,hx.mass W,mul_div_cancel_right₀ _ log_two_pos.ne'] at h
  exact h

/-- A varying tolerance going to zero is eventually smaller than any
fixed positive tolerance in the inner minimax bound. -/
theorem ultra_lower (mode : Mode) (hk : 0 < k) (C : Format)
    {U : Ultrafilter ℕ} (cof : (U : Filter ℕ) ≤ atTop)
    (tb : Tendsto β atTop (𝓝 0)) {u : ℝ} (hu : u < (z*velocity l m)^k) :
    ∀ᶠ n in (U : Filter ℕ), u < mode.rate k C (x n) (duration l n)
      (low x l n) (high x l n) 1 (β n) := by
  obtain ⟨W⟩ := hx.window U cof
  have band := (eventually_band hx).filter_mono cof
  have h := hu.trans_le (inner_lower st np hx mode hk C cof)
  obtain ⟨_,⟨b,hb,rfl⟩,lt⟩ := exists_lt_of_lt_csSup
    (Set.nonempty_Ioi.image (mode.F U k C x (duration l) (low x l) (high x l) 1)) h
  have fall := (tb.eventually (gt_mem_nhds (show 0 < b from hb))).filter_mono cof
  filter_upwards [(mode.F_lim W band k 1 C b).eventually (lt_mem_nhds lt),fall] with n hn hb'
  exact lt_of_lt_of_le hn (mode.rate_mono _ _ _ _ _ _ le_rfl (le_of_lt hb'))

theorem rate_limit (mode : Mode) (hk : 0 < k) (f : FullFormat C)
    (tb : Tendsto β atTop (𝓝 0)) (bp : ∀ᶠ n in atTop, 0 ≤ β n)
    (hr : ∀ᶠ n in atTop, ∀ r, Offset C (β n*duration l n) (phase l m r)) :
    Tendsto (fun n => mode.rate k C (x n) (duration l n)
      (low x l n) (high x l n) 1 (β n)) atTop (𝓝 ((z * velocity l m)^k)) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U cof
  apply tendsto_order.mpr
  exact ⟨fun _ hu => ultra_lower st np hx mode hk C cof tb hu,
    fun _ hu => (eventually_upper hx mode k f bp hr hu).filter_mono cof⟩

omit st np hx in
theorem available_offsets
    (cost : Tendsto (fun n => β n * duration l n) atTop atTop ∨
      (PhaseSupport C l m ∧ ∀ᶠ n in atTop, 0 ≤ β n)) :
    (∀ᶠ n in atTop, 0 ≤ β n) ∧
      (∀ᶠ n in atTop, ∀ r, Offset C (β n*duration l n) (phase l m r)) := by
  rcases cost with grow|⟨p,hb⟩
  · constructor
    · filter_upwards [grow.eventually (eventually_gt_atTop 0)] with n hn
      exact (pos_of_mul_pos_left hn (Nat.cast_nonneg _)).le
    · filter_upwards [grow.eventually (eventually_ge_atTop
        (∑ r : Fin l, ratHeight (phase l m r)))] with n hn
      exact offsets_of_height hn
  · refine ⟨hb,?_⟩
    filter_upwards [hb] with n hn
    exact p.offsets (mul_nonneg hn (Nat.cast_nonneg _))

/-- Tolerances are indexed by construction depth. The first condition
allows unbounded absolute budget. The second allows budget zero. -/
theorem fraction_limit (mode : Mode) (hk : 0 < k) (f : FullFormat C)
    (tb : Tendsto β atTop (𝓝 0))
    (cost : Tendsto (fun n => β n * duration l n) atTop atTop ∨
      (PhaseSupport C l m ∧ ∀ᶠ n in atTop, 0 ≤ β n)) :
    Tendsto (fraction mode k C x l β) atTop (𝓝 (z^k)) := by
  apply fraction_of_rate hx mode k C
  have p := available_offsets cost
  exact rate_limit st np hx mode hk f tb p.1 p.2

end

/-- End-to-end form of the last assertion of §6.4. The same integer
windows work for all three conventions, all arities, all admissible
formats and every tolerance sequence indexed by the window length. -/
theorem initial_segment_limit (lp : 0 < l) (h : 1/gamma < (m:ℝ)/l)
    (upper : (m:ℝ)/l < 1) (hz : z ∈ Set.Icc 0 1) :
    ∃ x : ℕ → ℕ, Initial x l m z ∧
      ∀ (mode : Mode) (k : ℕ), 0 < k → ∀ C : Format, FullFormat C →
      ∀ β : ℕ → ℝ, Tendsto β atTop (𝓝 0) →
      (Tendsto (fun N => β N*N) atTop atTop ∨
        (PhaseSupport C l m ∧ ∀ᶠ N in atTop, 0 ≤ β N)) →
      Tendsto (fraction mode k C x l (β ∘ duration l)) atTop (𝓝 (z^k)) := by
  obtain ⟨x,hx⟩ := initial_segment lp h upper hz
  refine ⟨x,hx,?_⟩
  intro mode k hk C f β tb cost
  have g := duration_grow lp
  apply fraction_limit st np hx mode hk f (tb.comp g)
  exact cost.imp (fun h => h.comp g) (fun h => ⟨h.1,g.eventually h.2⟩)

/-- At z = 1 the counting upper bound requires no periodic tail and no
condition on the absolute budget. -/
theorem full_at_one (hx : Initial x l m 1) (mode : Mode) (hk : 0 < k)
    (C : Format) (tb : Tendsto β atTop (𝓝 0)) :
    Tendsto (fraction mode k C x l β) atTop (𝓝 1) := by
  rw [← one_pow k]
  apply fraction_of_rate hx mode k C
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U cof
  apply tendsto_order.mpr
  refine ⟨fun _ hu => ultra_lower st np hx mode hk C cof tb hu, ?_⟩
  intro u hu
  rw [one_mul] at hu
  filter_upwards [(((full_limit hx).pow k).eventually (gt_mem_nhds hu)).filter_mono cof]
    with n hn
  have le : mode.count k C (x n) (duration l n) (low x l n) (high x l n) (β n) ∅ ≤
      (levels (low x l n) (high x l n)).card ^ k := by
    cases mode <;> exact number_le _ _ _
  have e := (best_le _ (s:=1) (B:=∅) (by simp)).trans le
  unfold Mode.rate
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by positivity))
  rw [Nat.cast_pow,← div_pow]
  exact hn

omit st np in
theorem periodic_at_zero (hx : Initial x l m 0) (n : ℕ) : Periodic (x n) l m 0 (4^n) := by
  intro i _ hi
  rw [hx.uses n i hi]
  simp [schedule,touches,PrescriptionBridge.initialClosed]

omit st np in
/-- For the wholly periodic word, the minimum is exactly zero as soon
as the phases can be used in the coefficient budget. -/
theorem zero_count (hx : Initial x l m 0) (mode : Mode) (hk : 0 < k)
    (f : FullFormat C) (n : ℕ) (band : Band (x n) (duration l n) (low x l n) (high x l n))
    (bp : 0 ≤ β n) (hr : ∀ r, Offset C (β n*duration l n) (phase l m r)) :
    best 1 (mode.count k C (x n) (duration l n) (low x l n) (high x l n) (β n)) = 0 := by
  let B : Finset ℂ := {(parameter (x n) l m 0 : ℂ)}
  have obs : Obstruction C B (β n*duration l n) (x n) (duration l n) 0 := by
    simpa only [B,duration,Nat.mul_zero] using
      (periodic_at_zero hx n).obstruct hx.lower hx.upper hx.rises f hr
  apply Nat.eq_zero_of_le_zero
  apply (best_le _ (B:=B) (by simp [B])).trans
  apply (mode.sandwich k C B band bp).2.trans
  apply Nat.le_of_eq
  rw [exactCount,number,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨h,ex⟩ := Finset.mem_filter.mp hv
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨a,b⟩ := mem_levels.mp (mem_tuples.mp h i)
  have lt := hits_lt (band.1.trans a.le) (b.trans_le band.2.2)
  obtain ⟨u,t,hu,ht,r,hr,e⟩ := obs _ (Nat.zero_le _) lt
  exact ex.2.2 (bad f hu ht hr _ i e)

omit st np in
theorem empty_at_zero (hx : Initial x l m 0) (mode : Mode) (hk : 0 < k)
    (f : FullFormat C)
    (cost : Tendsto (fun n => β n * duration l n) atTop atTop ∨
      (PhaseSupport C l m ∧ ∀ᶠ n in atTop, 0 ≤ β n)) :
    ∀ᶠ n in atTop, fraction mode k C x l β n = 0 := by
  obtain ⟨bp,hr⟩ := available_offsets cost
  filter_upwards [eventually_band hx,bp,hr] with n hn hp hw
  unfold fraction
  rw [zero_count hx mode hk f n hn hp hw,Nat.cast_zero,zero_div]

end Crossings.Tail
