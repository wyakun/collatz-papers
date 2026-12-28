module
public import Crossings.Orbit.Term

/-! One time class contributes at most countably many levels outside the removed intervals. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

/-- A collection of levels outside the open set, all in one time class.
Continuity of the dates is not needed here. -/
structure BandClass (T : Set ℝ) : Prop where
  clean : T ⊆ W.band \ W.removed W.Shadow
  same : ∀ l ∈ T, ∀ r ∈ T, W.BClass (W.q l) (W.q r)

namespace BandClass
variable {W : Window U H J x} {T : Set ℝ}
variable (C : W.BandClass T) (F : W.Expansion) (o : T)

include C in
theorem in_base (a b : T) : W.S (W.I b) - W.S (W.I a) ∈ W.scale.B :=
  (W.BClass_iff (W.at_I a) (W.at_I b) (W.I_lim a) (W.I_lim b)).mp
    (C.same _ a.property _ b.property)

include C in
theorem support_iff (a b : T) (i : Place → ℝ) :
    F.coeff (W.S (W.I a) - W.S (W.I o)) i ≠ F.coeff (W.S (W.I b) - W.S (W.I o)) i ↔
    F.coeff (W.S (W.I b) - W.S (W.I a)) i ≠ 0 := by
  have e : W.S (W.I b) - W.S (W.I a) = W.S (W.I b) - W.S (W.I o) -
      (W.S (W.I a) - W.S (W.I o)) := by ring
  rw [e,F.sub (C.in_base o b) (W.scale.O.sub_mem (W.S_int _) (W.S_int _))
    (C.in_base o a) (W.scale.O.sub_mem (W.S_int _) (W.S_int _)),Finsupp.sub_apply,sub_ne_zero]
  exact ne_comm

include C in
def data : ClassExpansion T (Place → ℝ) W.scale.K where
  coeff a i := F.coeff (W.S (W.I a) - W.S (W.I o)) i
  tag a := W.slopeTag a
  weight i := -i v3
  scarce a b := by
    apply (F.coeff (W.S (W.I b) - W.S (W.I a))).support.finite_toSet.subset
    intro i h
    exact Finsupp.mem_support_iff.mpr ((C.support_iff F o a b i).mp h)
  bounds a b h i ne :=
    F.between (C.clean a.property).1 (le_of_lt h) ((C.support_iff F o a b i).mp ne)

theorem survives : (C.data F o).Survives := by
  intro a b d hab hbd
  have ha := (C.clean a.property).1
  have hd := (C.clean d.property).1
  by_contra no
  apply (C.clean b.property).2
  refine ⟨a,d,ha,hd,⟨hab,hbd⟩,F.shadow (C.in_base a d) ?_⟩
  intro i hi
  by_contra ne
  exact no ⟨i,(C.support_iff F o a d i).mpr hi,not_or.mp ne⟩

include C F in
theorem count : T.Countable := by
  rcases T.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · exact countable_empty
  let t : T := ⟨a,ha⟩
  exact (C.data F t).countable (C.survives F t)

include C in
theorem card_between (l r : T) :
    (Icc l r).Finite ∧ (Icc l r).ncard ≤
      2 * ((F.coeff (W.S (W.I r) - W.S (W.I l))).support.card + 1) := by
  have e : {i | (C.data F l).coeff l i ≠ (C.data F l).coeff r i} =
      ((F.coeff (W.S (W.I r) - W.S (W.I l))).support : Set (Place → ℝ)) := by
    ext i
    exact (C.support_iff F l l r i).trans Finsupp.mem_support_iff.symm
  have s := C.survives F l
  refine ⟨(C.data F l).finite_between s _ _,?_⟩
  simpa only [e,Set.ncard_coe_finset] using (C.data F l).survivor_bound s l r

end BandClass

theorem light_of_expansion (F : W.Expansion) : W.Light W.Shadow W.BClass := by
  intro D same
  have C : W.BandClass (W.q ⁻¹' D ∩ W.G W.Shadow) :=
    ⟨fun _ h => ⟨h.2.1,h.2.2.1⟩,fun _ h _ k => same _ h.1 _ k.1⟩
  exact C.count F

end Crossings.Geometry.Window
