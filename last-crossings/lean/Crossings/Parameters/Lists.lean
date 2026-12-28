module
public import Crossings.Parameters.Affine
public import Crossings.Finite.PointLaw

/-! Variable finite parameter lists in the complex ultrapower. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Parameters Real

open scoped Topology
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)


variable {s k : ℕ} {B : ℕ → Finset ℂ} {h : ℕ → ℝ}

/-- Choose a single (finite) tuple of complex parameters. -/
theorem lists (hb : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s) :
    ∃ b : Set (A U), b.Finite ∧ ∀ z : ℕ → ℂ,
      (∀ᶠ n in (U : Filter ℕ), z n = 1 ∨ z n ∈ B n) → seq U z ∈ b := by
  classical
  let f (n : ℕ) (i : Fin (s+1)) : ℂ :=
    if lt : i.val < (B n).card then ((B n).equivFin.symm ⟨i.val,lt⟩).val else 1
  refine ⟨range (fun i => seq U (fun n => f n i)),finite_range _,?_⟩
  intro z hz
  have m : ∀ᶠ n in (U : Filter ℕ), ∃ i, f n i = z n := by
    filter_upwards [hb,hz] with n hn hzn
    rcases hzn with e | mem
    · exact ⟨⟨s,Nat.lt_succ_self _⟩,by simp [f,hn.not_gt,e]⟩
    let i := (B n).equivFin ⟨z n,mem⟩
    exact ⟨⟨i.val,i.isLt.trans_le (hn.trans (Nat.le_succ _))⟩,by
      simp only [f,dite_eq_left i.isLt]
      simp [i]⟩
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp m
  exact ⟨i,seq_eq.mpr hi⟩

theorem rational_small (lim : W.scale.Rate h 0) (c : ℕ → ℚ)
    (hc : ∀ᶠ n in (U : Filter ℕ), ratHeight (c n) ≤ h n) :
    seq U c ∈ W.scale.small := by
  apply (W.scale.mem_small c).mpr
  exact (W.scale.rate_const 0).squeeze lim (hc.mono fun n hn => ⟨Arithmetic.ht_nonneg _,hn⟩)

theorem choices (hb : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s)
    (lim : W.scale.Rate h 0) :
    ∃ b : Set (A U), b.Countable ∧ Finite.Allowed U (W.smallField b) ∅ B h ∧
      ∀ P, Finite.Allowed U (W.coeffField b) P B h := by
  obtain ⟨b,f,p⟩ := lists hb
  have a : Finite.Allowed U (W.smallField b) ∅ B h :=
    ⟨fun c hc => base _ _ ⟨seq U c,W.rational_small lim c hc,rfl⟩,
      fun _ hp => (Finset.notMem_empty _ hp).elim,fun z hz => param _ (p z hz)⟩
  refine ⟨b,f.countable,a,fun P => ⟨fun c hc => W.small_coeff _ (a.coeff c hc),
    ?_,fun z hz => W.small_coeff _ (a.param z hz)⟩⟩
  intro q _ e
  apply base
  apply power_mem W.scale (p := q)
  refine ⟨e,?_⟩
  rw [pwr,inc_seq]
  apply seq_eq.mpr
  apply Eventually.of_forall
  intro n
  change (((q.val:ℚ) ^ e n : ℚ) : ℂ) = (q.val:ℂ) ^ e n
  simp

variable {C : Finite.Format} {b : Set (A U)}

theorem independent (xok : Finite.Allowed U (W.smallField b) ∅ B h)
    (yok : Finite.Allowed U (W.coeffField b) C.P B h) {v : Fin k → ℝ}
    (hv : ∀ i, v i ∈ Icc 0 W.T) (ev : W.event b k v)
    (j : ℕ → Fin k → ℕ) (hj : ∀ᶠ n in (U : Filter ℕ), ∀ i, j n i ≤ J n)
    (lim : ∀ i, Lim U H (fun n => j n i) (v i)) : Finite.Independent U C B h x j := by
  have bd (i) : Within U J (fun n => j n i) := hj.mono fun _ m => m i
  have a := W.observe hv ev (fun i n => j n i) (fun i => ⟨bd i,lim i⟩)
  refine ⟨⟨_,yok,?_⟩,⟨_,xok,?_⟩⟩
  · have eq : (fun i => Finite.up U fun n => Finite.states (Finite.shortcut (x n) ∘ j n) i) =
        fun i => W.embed (W.N (fun n => j n i)) := by
      funext i
      change _ = inc U (W.N _).val
      rw [← W.N_val (bd i),inc_seq]
      apply seq_eq.mpr
      exact Eventually.of_forall fun n => by simp [Finite.states,Finite.shortcut]
    rw [eq]
    exact a.2
  · have eq : (fun i => Finite.up U fun n => Finite.pairs (Finite.shortcut (x n) ∘ j n) i) =
        Sum.elim (fun i => W.embed (W.S (fun n => j n i)))
          (fun i => W.embed (W.X (fun n => j n i))) := by
      funext i
      rcases i with i | i
      · exact congrArg (inc U) (W.S_val (bd i))
      · exact congrArg (inc U) (W.X_val (bd i))
    rw [eq]
    exact a.1

variable (input : Schlickewei) (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)

include input np in
theorem one_position (C : Finite.Format) (hb : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s)
    (lim : W.scale.Rate h 0) :
    ∃ E : Set ℝ, ClassCover W.BClass E ∧ ∀ t ∈ Icc 0 W.T, t ∉ E →
      ∀ i : ℕ → ℕ, Within U J i → Lim U H i t →
        Finite.Independent (k:=1) U C B h x (fun n _ => i n) := by
  obtain ⟨b,k,a,d⟩ := W.choices hb lim
  have e := W.event_data input np k
  let v : Fin 0 → ℝ := Fin.elim0
  refine ⟨_,e.exc 0 v (fun i => i.elim0) (e.empty v),?_⟩
  intro t ht good i hi li
  have m : W.event b 1 (Fin.cons t v) := Classical.byContradiction fun no => good ⟨ht,no⟩
  refine W.independent a (d _) ?_ m _ (hi.mono fun n hn _ => hn) ?_
  · intro j
    rw [Subsingleton.elim j 0,Fin.cons_zero]
    exact ht
  · intro j
    rw [Subsingleton.elim j 0,Fin.cons_zero]
    exact li

include input np in
theorem samples {N : ℕ → ℕ} (V : Window U (Finite.size N) N x) (k : ℕ) (C : Finite.Format)
    {β : ℕ → ℝ} (hb : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s)
    (lim : Tendsto β U (𝓝 0)) :
    ∃ P : Event, EventData V.T V.BClass P ∧ ∀ v : Fin k → ℝ, (∀ i, v i ∈ Icc 0 V.T) →
      P k v → Finite.Samples U C B β x N v := by
  have m : V.scale.Rate (Finite.cap N β) 0 :=
    lim.congr' (V.grow_pos.mono fun n hn => (mul_div_cancel_right₀ (β n) hn.ne').symm)
  obtain ⟨b,c,a,d⟩ := V.choices hb m
  exact ⟨_,V.event_data input np c,fun v hv e => V.independent a (d C.P) hv e⟩

end Crossings.Geometry.Window
