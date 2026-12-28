module
public import Crossings.Parameters.Affine
public import Crossings.Orbit.Corollaries

/-! Both observations fail on every removed component, separately. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Parameters Real MeasureTheory

open scoped Topology
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)


section
variable {E : Type*} [Field E] {F : Subfield E} {X Y : Fin 2 → E}

theorem pair_obstructed (a : Fin 2 → F) (C : E)
    (h : ∀ i, Y i = C + X i * (a i).val) :
    ¬AlgebraicIndependent F (Sum.elim Y X) := by
  intro ai
  let f : Fin 2 ⊕ Fin 2 → F := Sum.elim ![1,-1] ![-a 0,a 1]
  have r : ∑ i, f i • Sum.elim Y X i = 0 := by
    rw [Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_two]
    change (1 : F) • Y 0 + (-1 : F) • Y 1 +
      (-a 0 • X 0 + a 1 • X 1) = 0
    simp only [Algebra.smul_def,h,map_one,map_neg,neg_mul,one_mul]
    change C + X 0 * (a 0).val + -(C + X 1 * (a 1).val) +
      (-((a 0).val * X 0) + (a 1).val * X 1) = 0
    ring
  exact one_ne_zero (Fintype.linearIndependent_iff.mp ai.linearIndependent f r (.inl 0))

theorem states_obstructed (a : Fin 2 → F) (C : E)
    (hX : ∀ i, X i ∈ F) (nz : ∀ i, X i ≠ 0)
    (h : ∀ i, X i * (Y i - (a i).val) = C) : ¬AlgebraicIndependent F Y := by
  intro ai
  have inj := (affine ai hX (b := fun i => -(X i * (a i).val))
    (fun i => F.neg_mem (F.mul_mem (hX i) (a i).property)) nz).injective
  have eq (i) : Y i * X i + -(X i * (a i).val) = C := by
    rw [mul_comm,←sub_eq_add_neg,←mul_sub,h]
  exact zero_ne_one (inj ((eq 0).trans (eq 1).symm))
end

def stateField (b : Set (A U)) := enlarge (wideC W.scale) b

def StateAI (b : Set (A U)) {k : ℕ} (j : Fin k → ℕ → ℕ) : Prop :=
  AlgebraicIndependent (W.stateField b) (fun i => W.embed (W.N (j i)))

def PairAI (b : Set (A U)) {k : ℕ} (j : Fin k → ℕ → ℕ) : Prop :=
  AlgebraicIndependent (W.smallField b)
    (Sum.elim (fun i => W.embed (W.S (j i))) (fun i => W.embed (W.X (j i))))

/-- The two exact coefficient fields in the statement. -/
def Both (b : Set (A U)) : Event := fun _ v =>
  ∀ j, W.Dates v j → W.StateAI b j ∧ W.PairAI b j

variable {k : ℕ} {v : Fin k → ℝ} {b : Set (A U)}

theorem both (hv : ∀ i, v i ∈ Icc 0 W.T) (ev : W.event b k v) : W.Both b k v := by
  intro j h
  obtain ⟨p,s⟩ := W.observe hv ev j h
  exact ⟨ai_mono (enlarge_mono le_rfl (subset_insert _ _)) s,p⟩

theorem dates_dependent (b : Set (A U)) {c d : ℝ} (lt : c < d)
    (sub : Icc c d ⊆ W.removed W.Shadow) {j : Fin 2 → ℕ → ℕ}
    (hj : W.Dates ![W.q c,W.q d] j) :
    ¬W.StateAI b j ∧ ¬W.PairAI b j := by
  obtain ⟨z,a,a',e,e'⟩ := W.shadow_of_segment lt.le sub
  obtain ⟨u,hu,_⟩ := W.chart_all_dates (c := c) (z := z) ⟨a,e⟩ (hj 0).1 (hj 0).2
  obtain ⟨v,hv,_⟩ := W.chart_all_dates (c := d) (z := z) ⟨a',e'⟩ (hj 1).1 (hj 1).2
  let y := ![u,v]
  have h i : W.S (j i) = z + W.X (j i) * (y i).val := by
    fin_cases i
    · exact hu
    · exact hv
  have s i : W.embed (y i).val ∈ W.smallField b := base _ _ (W.embed_small (y i).property)
  have u : W.smallField b ≤ W.stateField b := enlarge_mono (small_wide W.scale) le_rfl
  constructor
  · apply states_obstructed (X := fun i => W.embed (W.X (j i)))
      (fun i => ⟨_,u (s i)⟩) (W.embed (z+W.N 0))
      (fun i => base _ _ (W.embed_base (W.X_B _))) (fun i => (map_ne_zero _).mpr (W.X_ne _))
    intro i
    change W.embed (W.X (j i)) * (W.embed (W.N (j i)) - W.embed (y i).val) = _
    rw [← map_sub,←map_mul,mul_sub,←sub_add_cancel (W.X _ * W.N _) (W.N 0)]
    change W.embed (W.S (j i) + W.N 0 - W.X (j i) * (y i).val) = _
    rw [h]
    congr 1
    ring
  · apply pair_obstructed (fun i => ⟨_,s i⟩) (W.embed z)
    intro i
    change W.embed (W.S (j i)) = _
    rw [h,map_add,map_mul]

theorem crossing_dates (c d : ℝ) : W.Dates ![W.q c,W.q d] ![W.I c,W.I d] := by
  intro i
  fin_cases i
  · exact ⟨W.at_I c,W.I_lim c⟩
  · exact ⟨W.at_I d,W.I_lim d⟩

theorem removed_dependent (b : Set (A U)) {c d : ℝ} (lt : c < d)
    (sub : Icc c d ⊆ W.removed W.Shadow) :
    ¬W.StateAI b ![W.I c,W.I d] ∧ ¬W.PairAI b ![W.I c,W.I d] :=
  W.dates_dependent b lt sub (W.crossing_dates c d)

/-- Even the success of just one observation at some choice of
representatives forces the same maximality bound. -/
def EitherAtSome (b : Set (A U)) : Event := fun _ v =>
  ∃ j, W.Dates v j ∧ (W.StateAI b j ∨ W.PairAI b j)

theorem either_dependent (b : Set (A U)) : W.Dependent W.Shadow (W.EitherAtSome b) := by
  rintro c d lt sub ⟨j,hj,h⟩
  exact not_or.mpr (W.dates_dependent b lt sub hj) h

theorem either_of_both (hv : ∀ i, v i ∈ Icc 0 W.T) (h : W.Both b k v) :
    W.EitherAtSome b k v := by
  have d : W.Dates v (W.date ∘ v) := fun i => ⟨W.at_date _,W.date_lim (hv i)⟩
  exact ⟨_,d,Or.inl (h _ d).1⟩

theorem both_dependent (b : Set (A U)) : W.Dependent W.Shadow (W.Both b) := by
  intro c d lt sub h
  exact (W.removed_dependent b lt sub).1 (h _ (W.crossing_dates c d)).1

theorem event_dependent (b : Set (A U)) : W.Dependent W.Shadow (W.event b) := by
  intro c d lt sub h
  apply W.both_dependent b c d lt sub
  refine W.both ?_ h
  intro i
  fin_cases i
  · exact W.q_mem c
  · exact W.q_mem d

theorem robust_observe {l : Fin k → ℝ} (mem : ∀ i, l i ∈ W.G W.Shadow)
    (e : W.Both b k (W.q ∘ l)) (j : Fin k → ℕ → ℕ)
    (adm : ∀ i, W.RobustDate (l i) (j i)) :
    W.StateAI b j ∧ W.PairAI b j :=
  e j fun i => (W.robust_iff (mem i).1 (mem i).2.2 _).mp (adm i)

end Crossings.Geometry.Window
