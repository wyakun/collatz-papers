module
public import Crossings.Parameters.Diagonal

/-! Coordinatewise subfields and finitary transfer. -/
@[expose] public section
noncomputable section
namespace Crossings.Parameters
open Filter Set Arithmetic

open scoped Topology
variable {U : Ultrafilter ℕ}


variable {A : Type*} [Field A] {I : Type*}

theorem rep_mem_iff {F : Subfield A} {f : ℕ → A} :
    (∀ᶠ n in (U : Filter ℕ), rep (seq U f) n ∈ F) ↔
      ∀ᶠ n in (U : Filter ℕ), f n ∈ F := by
  apply eventually_congr
  filter_upwards [rep_seq U f] with n e
  rw [e]

def component (U : Ultrafilter ℕ) (F : Subfield A) : Subfield (Ultra U A) where
  carrier := {x | ∀ᶠ n in (U : Filter ℕ), rep x n ∈ F}
  zero_mem' := (rep_mem_iff (U := U) (f := fun _ => 0) (F := F)).mpr
    (Eventually.of_forall fun _ => zero_mem _)
  one_mem' := (rep_mem_iff (U := U) (f := fun _ => 1) (F := F)).mpr
    (Eventually.of_forall fun _ => one_mem _)
  neg_mem' := by
    intro x
    induction x using Germ.inductionOn with
    | _ f =>
      intro h
      exact (rep_mem_iff (U := U) (f := -f) (F := F)).mpr
        ((rep_mem_iff (f := f)).mp h |>.mono fun _ h => neg_mem h)
  inv_mem' := by
    intro x
    induction x using Germ.inductionOn with
    | _ f =>
      intro h
      exact (rep_mem_iff (U := U) (f := f⁻¹) (F := F)).mpr
        ((rep_mem_iff (f := f)).mp h |>.mono fun _ h => inv_mem h)
  add_mem' := by
    intro x y
    induction x,y using Germ.inductionOn₂ with
    | _ f g =>
      intro h k
      exact (rep_mem_iff (U := U) (f := f+g) (F := F)).mpr
        ((((rep_mem_iff (f := f)).mp h).and ((rep_mem_iff (f := g)).mp k)).mono
          fun _ e => add_mem e.1 e.2)
  mul_mem' := by
    intro x y
    induction x,y using Germ.inductionOn₂ with
    | _ f g =>
      intro h k
      exact (rep_mem_iff (U := U) (f := f*g) (F := F)).mpr
        ((((rep_mem_iff (f := f)).mp h).and ((rep_mem_iff (f := g)).mp k)).mono
          fun _ e => mul_mem e.1 e.2)

theorem component_mem {F : Subfield A} {f : ℕ → A} :
    seq U f ∈ component U F ↔ ∀ᶠ n in (U : Filter ℕ), f n ∈ F := rep_mem_iff

theorem component_li [Fintype I] {F : Subfield A} {z : ℕ → I → A}
    (h : ∀ᶠ n in (U : Filter ℕ), LinearIndependent F (z n)) :
    LinearIndependent (component U F) (fun i => seq U fun n => z n i) := by
  apply li_subfield.mpr
  intro a ha e i
  rw [←seq_rep (a i)]
  apply seq_zero.mpr
  have g : ∀ᶠ n in (U : Filter ℕ), ∑ j, rep (a j) n * z n j = 0 := by
    apply seq_zero.mp
    rw [seq_sum Finset.univ (fun j n => rep (a j) n * z n j)]
    change ∑ j, seq U (rep (a j)) * seq U (fun n => z n j) = 0
    simpa only [seq_rep] using e
  have k : ∀ᶠ n in (U : Filter ℕ), ∀ j, rep (a j) n ∈ F := eventually_all.mpr ha
  filter_upwards [g,k,h] with n gn kn hn
  exact li_subfield.mp hn (fun j => rep (a j) n) kn gn i

abbrev mval (x : I → A) (m : I →₀ ℕ) := m.prod (fun i k => x i ^ k)

theorem seq_mval (U : Ultrafilter ℕ) (z : ℕ → I → A) (m : I →₀ ℕ) :
    seq U (fun n => mval (z n) m) = mval (fun i => seq U fun n => z n i) m :=
  seq_prod m.support (fun j n => z n j ^ m j)

theorem component_ai {F : Subfield A} {z : ℕ → I → A}
    (h : ∀ᶠ n in (U : Filter ℕ), AlgebraicIndependent F (z n)) :
    AlgebraicIndependent (component U F) (fun i => seq U fun n => z n i) := by
  rw [ai_iff,linearIndependent_iff_finset_linearIndependent]
  intro t
  have g : ∀ᶠ n in (U : Filter ℕ),
      LinearIndependent F (fun i : t => mval (z n) i.val) :=
    h.mono fun n hn => linearIndependent_iff_finset_linearIndependent.mp (ai_iff.mp hn) t
  have e := component_li g
  simp only [seq_mval] at e
  exact e

theorem component_alg {F : Subfield A} {f : ℕ → A}
    (h : IsAlgebraic (component U F) (seq U f)) :
    ∀ᶠ n in (U : Filter ℕ), IsAlgebraic F (f n) := by
  by_contra e
  have g : ∀ᶠ n in (U : Filter ℕ), AlgebraicIndependent F ![f n] :=
    (not_eventually.mp e).eventually.mono fun n hn => algebraicIndependent_iff_transcendental.mpr hn
  have a := component_ai g
  have eq : (fun i : Fin 1 => seq U (fun n => ![f n] i)) = ![seq U f] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [eq,algebraicIndependent_iff_transcendental] at a
  exact a h

/-- A finite coefficient matrix separates a linear relation into
relations over its entries' field. -/
theorem matrix_li {M L F : Subfield A} (le : M ≤ L)
    (clear : ∀ (a : I → A), (∀ i, a i ∈ F) →
      ∃ d : A, d ≠ 0 ∧ ∃ T : Finset A, LinearIndepOn L id (T : Set A) ∧
      ∀ i, d * a i ∈ Submodule.span M (T : Set A))
    [Fintype I] {z : I → A} (h : LinearIndependent M z) (g : ∀ i, z i ∈ L) :
    LinearIndependent F z := by
  classical
  apply li_subfield.mpr
  intro x hx e
  obtain ⟨d,nd,T,lt,ht⟩ := clear x hx
  let b := fun j : T => j.val
  have bt : LinearIndependent L b := lt
  have ha (i : I) : d * x i ∈ Submodule.span M (range b) := by
    rw [show range b = (T : Set A) from Subtype.range_coe]
    exact ht i
  choose a ea using fun i => (Submodule.mem_span_range_iff_exists_fun M).mp (ha i)
  let f : T → A := fun j => ∑ i, (a i j).val * z i
  have hf : ∑ j, f j * b j = 0 := by
    have de := congrArg (d * ·) e
    simp only [Finset.mul_sum,← mul_assoc,← ea,mul_zero] at de
    unfold f
    simp only [Finset.sum_mul] at de ⊢
    rw [Finset.sum_comm]
    convert! de using 2
    apply Finset.sum_congr rfl
    intro j _
    exact mul_right_comm _ _ _
  have r : ∀ j, f j = 0 := li_subfield.mp bt f (fun j => L.sum_mem fun i _ =>
    L.mul_mem (le (a i j).property) (g i)) hf
  have all (j : T) := li_subfield.mp h (fun i => (a i j).val)
    (fun i => (a i j).property) (r j)
  intro i
  apply (mul_eq_zero.mp _).resolve_left nd
  rw [←ea]
  exact Finset.sum_eq_zero fun j _ =>
    show (a i j).val * b j = 0 by rw [all j i,zero_mul]

open Submodule
variable (F : Subfield (Ultra U A))

/-- First-level coefficients whose arbitrary variations are also
controlled on the selected diagonal. -/
def ground := LF F ⊓ component U F

/-- Adjoin all fixed first-level constants. -/
def extended := Subfield.closure ((ground F : Set (Ultra U (Ultra U A))) ∪ range (const U _))

theorem ground_mono : F.map (const U _) ≤ ground F := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨LF_const hx,(component_mem (f := fun _ => x)).mpr (Eventually.of_forall fun _ => hx)⟩

theorem ground_le : ground F ≤ extended F :=
  fun _ h => Subfield.subset_closure (.inl h)

theorem const_extended (x : Ultra U A) : const U _ x ∈ extended F :=
  Subfield.subset_closure (.inr (Set.mem_range_self x))

theorem constants_clear (cof : (U : Filter ℕ) ≤ atTop) [Fintype I]
    (x : I → Ultra U (Ultra U A)) (hx : ∀ i, x i ∈ extended F) :
    ∃ d : Ultra U (Ultra U A), d ≠ 0 ∧ ∃ T : Finset (Ultra U (Ultra U A)),
      LinearIndepOn (LF F) id (T : Set (Ultra U (Ultra U A))) ∧
      ∀ i, d * x i ∈ span (ground F) (T : Set (Ultra U (Ultra U A))) := by
  classical
  let c := const U (Ultra U A)
  let G := range c
  have ops := span_ops (ground F) (T := G) ⟨1,map_one _⟩ (by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨a*b,map_mul _ _ _⟩)
  have sub : ∀ a ∈ ((ground F : Set (Ultra U (Ultra U A))) ∪ G), a ∈ span (ground F) G := by
    rintro a (ha|ha)
    · have g := smul_mem (span (ground F) G) (⟨a,ha⟩ : ground F) ops.one
      change a * 1 ∈ _ at g
      rwa [mul_one] at g
    · exact subset_span ha
  obtain ⟨d,_,ne,g⟩ := ops.common Finset.univ sub x (fun i _ => hx i)
  choose u hu gu using fun i => mem_span_finite_of_mem_span (g i (Finset.mem_univ i))
  let v := Finset.univ.biUnion u
  have hv : (v : Set (Ultra U (Ultra U A))) ⊆ G := by
    intro z hz
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hu i h
  obtain ⟨b,hb,e,lb⟩ := exists_linearIndependent (F.map c) (v : Set (Ultra U (Ultra U A)))
  have fb := v.finite_toSet.subset hb
  let _ := fb.fintype
  choose f hf using fun i : b => show ∃ a, c a = i.val from hv (hb i.property)
  have ce : c ∘ f = (fun i : b => i.val) := funext hf
  have l : LinearIndependent F f := (li_map c).mp (by rw [ce]; exact lb)
  refine ⟨d,ne,fb.toFinset,?_,?_⟩
  · rw [fb.coe_toFinset]
    have t : LinearIndependent (LF F) (c ∘ f) := diag_li cof l
    rw [ce] at t
    exact t
  · intro i
    rw [fb.coe_toFinset]
    have su : (u i : Set (Ultra U (Ultra U A))) ⊆ (v : Set (Ultra U (Ultra U A))) :=
      Finset.subset_biUnion_of_mem u (Finset.mem_univ i)
    apply span_le.mpr _ (gu i)
    intro z hz
    apply span_scalar_mono (ground_mono F)
    rw [e]
    exact subset_span (su hz)

theorem extended_ai (cof : (U : Filter ℕ) ≤ atTop) {z : I → Ultra U (Ultra U A)}
    (hz : ∀ i, z i ∈ LF F) (h : AlgebraicIndependent (component U F) z) :
    AlgebraicIndependent (extended F) z := by
  have a := ai_mono (show ground F ≤ component U F from inf_le_right) h
  rw [ai_iff,linearIndependent_iff_finset_linearIndependent] at a ⊢
  intro t
  apply matrix_li (show ground F ≤ LF F from inf_le_left) (constants_clear F cof) (a t)
  intro i
  exact (LF F).prod_mem fun j _ => (LF F).pow_mem (hz j) _

/-- Uniform specialization. An algebraic equation with fixed parameters
cannot introduce a new relation among elements in the diagonal field. -/
theorem specialize (cof : (U : Filter ℕ) ≤ atTop) {x : ℕ → Ultra U A}
    (h : seq U x ∈ LF F) (a : IsAlgebraic (extended F) (seq U x)) :
    ∀ᶠ n in (U : Filter ℕ), IsAlgebraic F (x n) := by
  apply component_alg
  by_contra e
  apply (show Transcendental (extended F) (seq U x) from ?_) a
  rw [← algebraicIndependent_iff_transcendental]
  apply extended_ai F cof _ (algebraicIndependent_iff_transcendental.mpr e)
  intro i
  rw [Subsingleton.elim i 0]
  exact h

end Crossings.Parameters
