module
public import Crossings.Arithmetic.Larger
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Finite denominators and restriction of scalars for polynomial tests. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter External Set Submodule


section
variable {A : Type*} [Field A]

/-- The denominator-clearing argument is also used for finite-format
tests with parameters. -/
structure ClosedOps (R : A → Prop) : Prop where
  one : R 1
  neg : ∀ {x}, R x → R (-x)
  add : ∀ {x y}, R x → R y → R (x+y)
  mul : ∀ {x y}, R x → R y → R (x*y)

namespace ClosedOps
variable {R : A → Prop} (h : ClosedOps R)
include h

theorem denominator {S : Set A} (sub : ∀ x ∈ S, R x) {x} (hx : x ∈ Subfield.closure S) :
    ∃ d, R d ∧ d ≠ 0 ∧ R (d*x) := by
  induction hx using Subfield.closure_induction with
  | mem x h₁ => exact ⟨1,h.one,one_ne_zero,by rw [one_mul]; exact sub x h₁⟩
  | one => exact ⟨1,h.one,one_ne_zero,by rw [one_mul]; exact h.one⟩
  | neg x _ ih =>
    obtain ⟨d,hd,nd,ad⟩ := ih
    exact ⟨d,hd,nd,by rw [mul_neg]; exact h.neg ad⟩
  | inv x _ ih =>
    by_cases e : x = 0
    · simpa only [e,inv_zero] using (show ∃ d, R d ∧ d ≠ 0 ∧ R (d*0) from
        by simpa only [e] using ih)
    obtain ⟨d,hd,nd,ad⟩ := ih
    exact ⟨d*x,ad,mul_ne_zero nd e,by rwa [mul_inv_cancel_right₀ e]⟩
  | mul x y _ _ ih jh =>
    obtain ⟨d,hd,nd,ad⟩ := ih
    obtain ⟨e,he,ne,ae⟩ := jh
    exact ⟨d*e,h.mul hd he,mul_ne_zero nd ne,
      by rw [show d*e*(x*y)=d*x*(e*y) by ring]; exact h.mul ad ae⟩
  | add x y _ _ ih jh =>
    obtain ⟨d,hd,nd,ad⟩ := ih
    obtain ⟨e,he,ne,ae⟩ := jh
    exact ⟨d*e,h.mul hd he,mul_ne_zero nd ne,
      by rw [show d*e*(x+y)=d*x*e+d*(e*y) by ring]; exact h.add (h.mul ad he) (h.mul hd ae)⟩

theorem common {ι : Type*} (t : Finset ι) {S : Set A} (sub : ∀ x ∈ S, R x)
    (x : ι → A) (hx : ∀ i ∈ t, x i ∈ Subfield.closure S) :
    ∃ d, R d ∧ d ≠ 0 ∧ ∀ i ∈ t, R (d*x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,h.one,one_ne_zero,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨d,hd,nd,ad⟩ := h.denominator sub (hx i (Finset.mem_insert_self _ _))
    obtain ⟨e,he,ne,ae⟩ := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    refine ⟨d*e,h.mul hd he,mul_ne_zero nd ne,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [mul_right_comm]
      exact h.mul ad he
    · rw [mul_assoc]
      exact h.mul hd (ae j hj)
end ClosedOps

theorem span_ops (K : Subfield A) {T : Set A} (one : 1 ∈ T)
    (mul : ∀ x ∈ T, ∀ y ∈ T, x*y ∈ T) : ClosedOps (fun x => x ∈ span K T) where
  one := subset_span one
  neg h := neg_mem h
  add x y := add_mem x y
  mul := by
    intro x y h g
    induction h using Submodule.span_induction with
    | mem x hx =>
      induction g using Submodule.span_induction with
      | mem y hy => exact subset_span (mul _ hx _ hy)
      | zero => rw [mul_zero]; exact zero_mem _
      | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
      | smul a y _ ih =>
        change x * (a.val * y) ∈ _
        rw [mul_left_comm]
        exact smul_mem _ a ih
    | zero => rw [zero_mul]; exact zero_mem _
    | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
    | smul a x _ ih =>
      change a.val * x * y ∈ _
      rw [mul_assoc]
      exact smul_mem _ a ih
end


namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U) {P : Finset Pr}

/-- Images of the bounded fields in the full rational ultrapower. -/
def BPQ (P : Finset Pr) : Subfield (Q U) := (s.BP P).toSubfield.map s.L.subtype
def BQ : Subfield (Q U) := s.B.toSubfield.map s.L.subtype

/-- The unrestricted field for a specified prime list. -/
def wide (P : Finset Pr) : Subfield (Q U) :=
  Subfield.closure ((s.small : Set (Q U)) ∪ {x | Pure P x})

def wideAll : Subfield (Q U) :=
  Subfield.closure ((s.small : Set (Q U)) ∪ {x | ∃ P, Pure P x})

theorem small_le_BPQ (P : Finset Pr) : s.small ≤ s.BPQ P := by
  intro x hx
  let y : s.L := ⟨x,s.small_le hx⟩
  exact ⟨y,(s.BP P).algebraMap_mem (⟨y,hx⟩ : s.K),rfl⟩

theorem BPQ_le (P : Finset Pr) : s.BPQ P ≤ s.L := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem BPQ_mem {x : s.L} : x.val ∈ s.BPQ P ↔ x ∈ s.BP P := by
  constructor
  · rintro ⟨y,h,e⟩
    exact (show y = x from Subtype.ext e) ▸ h
  · intro h
    exact ⟨x,h,rfl⟩

theorem BQ_mem {x : s.L} : x.val ∈ s.BQ ↔ x ∈ s.B := by
  constructor
  · rintro ⟨y,h,e⟩
    exact (show y = x from Subtype.ext e) ▸ h
  · intro h
    exact ⟨x,h,rfl⟩

theorem BPQ_pure {x : Q U} (h : Pure P x) (hx : x ∈ s.L) : x ∈ s.BPQ P :=
  ⟨⟨x,hx⟩,s.pure_mem (x := ⟨x,hx⟩) h,rfl⟩

theorem wide_mono {R : Finset Pr} (h : P ⊆ R) : s.wide P ≤ s.wide R := by
  apply Subfield.closure_le.mpr
  rintro x (e|e)
  · exact Subfield.subset_closure (.inl e)
  · exact Subfield.subset_closure (.inr (Pure.mono e h))

theorem BPQ_wide (P : Finset Pr) : s.BPQ P ≤ s.wide P := by
  rintro _ ⟨x,h,rfl⟩
  change x ∈ IntermediateField.adjoin _ _ at h
  induction h using IntermediateField.adjoin_induction with
  | mem x hx => exact Subfield.subset_closure (.inr hx)
  | algebraMap a => exact Subfield.subset_closure (.inl a.property)
  | add _ _ _ _ g h => exact add_mem g h
  | inv _ _ g => exact inv_mem g
  | mul _ _ _ _ g h => exact mul_mem g h

theorem BQ_le (P : Finset Pr) : s.BPQ P ≤ s.BQ := by
  rintro x ⟨y,h,rfl⟩
  exact ⟨y,s.BP_le P h,rfl⟩

theorem wide_le (P : Finset Pr) : s.wide P ≤ s.wideAll := by
  apply Subfield.closure_le.mpr
  rintro x (e|e)
  · exact Subfield.subset_closure (.inl e)
  · exact Subfield.subset_closure (.inr ⟨P,e⟩)

theorem BQ_wideAll : s.BQ ≤ s.wideAll := by
  rintro x ⟨y,h,rfl⟩
  obtain ⟨P,hP⟩ := s.B_iff.mp h
  exact s.wide_le P (s.BPQ_wide P ⟨y,hP,rfl⟩)

theorem wideAll_iff {x : Q U} : x ∈ s.wideAll ↔ ∃ P, x ∈ s.wide P := by
  constructor
  · intro h
    unfold wideAll at h
    induction h using Subfield.closure_induction with
    | mem x h =>
      rcases h with h|⟨P,h⟩
      · exact ⟨∅,Subfield.subset_closure (.inl h)⟩
      · exact ⟨P,Subfield.subset_closure (.inr h)⟩
    | one => exact ⟨∅,one_mem _⟩
    | neg _ _ ih =>
      obtain ⟨P,p⟩ := ih
      exact ⟨P,neg_mem p⟩
    | inv _ _ ih =>
      obtain ⟨P,p⟩ := ih
      exact ⟨P,inv_mem p⟩
    | add x y _ _ ih jh =>
      obtain ⟨P,p⟩ := ih
      obtain ⟨R,r⟩ := jh
      exact ⟨P ∪ R,add_mem (s.wide_mono Finset.subset_union_left p)
        (s.wide_mono Finset.subset_union_right r)⟩
    | mul x y _ _ ih jh =>
      obtain ⟨P,p⟩ := ih
      obtain ⟨R,r⟩ := jh
      exact ⟨P ∪ R,mul_mem (s.wide_mono Finset.subset_union_left p)
        (s.wide_mono Finset.subset_union_right r)⟩
  · rintro ⟨P,h⟩
    exact s.wide_le P h

theorem coefficient_span (input : Schlickewei) {I : Type*} [Fintype I]
    (x : I → Q U) (hx : ∀ i, x i ∈ s.wide P) :
    ∃ d : Q U, d ≠ 0 ∧ ∃ T : Finset (Q U), LinearIndepOn s.L id (T : Set (Q U)) ∧
      ∀ i, d * x i ∈ span (s.BPQ P) (T : Set (Q U)) := by
  classical
  let G := {z : Q U | Pure P z}
  have ops := span_ops s.small (T := G) (pure_one _ _)
    (fun _ h _ k => Pure.mul h k)
  have sub : ∀ a ∈ ((s.small : Set (Q U)) ∪ G), a ∈ span s.small G := by
    rintro a (ha|ha)
    · have g := smul_mem (span s.small G) (⟨a,ha⟩ : s.small) ops.one
      change a * 1 ∈ _ at g
      rwa [mul_one] at g
    · exact subset_span ha
  obtain ⟨d,_,ne,g⟩ := ops.common Finset.univ sub x (fun i _ => hx i)
  choose u hu gu using fun i => mem_span_finite_of_mem_span (g i (Finset.mem_univ i))
  let v := Finset.univ.biUnion u
  have hv : (v : Set (Q U)) ⊆ G := by
    intro z hz
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hu i h
  obtain ⟨b,hb,e,lb⟩ := exists_linearIndependent s.L (v : Set (Q U))
  have fb := v.finite_toSet.subset hb
  have incl : (v : Set (Q U)) ⊆ span (s.BPQ P) b := by
    intro z hz
    have h : z ∈ span s.L b := by rw [e]; exact subset_span hz
    obtain ⟨y,hy,r⟩ := s.ratio_of_mem input (P := P) (hv hz) (fun _ h => hv (hb h)) h
    have k : Pure P y := hv (hb hy)
    have j : Pure P z := hv hz
    have a := smul_mem (span (s.BPQ P) b) (⟨z/y,s.BPQ_pure (j.div k) r⟩ : s.BPQ P)
      (subset_span hy)
    change z/y*y ∈ _ at a
    rwa [div_mul_cancel₀ z k.nz] at a
  refine ⟨d,ne,fb.toFinset,?_,?_⟩
  · rw [fb.coe_toFinset]; exact lb
  · intro i
    rw [fb.coe_toFinset]
    have su : (u i : Set (Q U)) ⊆ (v : Set (Q U)) :=
      Finset.subset_biUnion_of_mem u (Finset.mem_univ i)
    exact span_le.mpr (su.trans incl) (span_scalar_mono (s.small_le_BPQ P) (gu i))

variable {I : Type*} [Fintype I]

theorem li_wide (input : Schlickewei) {z : I → Q U}
    (h : LinearIndependent (s.BPQ P) z) (g : ∀ i, z i ∈ s.L) :
    LinearIndependent (s.wide P) z := by
  classical
  apply li_subfield.mpr
  intro x hx e
  obtain ⟨d,nd,T,lt,ht⟩ := s.coefficient_span input x hx
  let b := fun j : T => j.val
  have bt : LinearIndependent s.L b := lt
  have ha (i : I) : d * x i ∈ span (s.BPQ P) (range b) := by
    rw [show range b = (T : Set (Q U)) from Subtype.range_coe]
    exact ht i
  choose a ea using fun i => (mem_span_range_iff_exists_fun (s.BPQ P)).mp (ha i)
  let f : T → Q U := fun j => ∑ i, (a i j).val * z i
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
  have r : ∀ j, f j = 0 := li_subfield.mp bt f (fun j => s.L.sum_mem fun i _ =>
    s.L.mul_mem (s.BPQ_le P (a i j).property) (g i)) hf
  have all (j : T) := li_subfield.mp h (fun i => (a i j).val)
    (fun i => (a i j).property) (r j)
  intro i
  apply (mul_eq_zero.mp _).resolve_left nd
  rw [←ea]
  exact Finset.sum_eq_zero fun j _ =>
    show (a i j).val * b j = 0 by rw [all j i,zero_mul]

theorem li_wideAll (input : Schlickewei) {z : I → Q U}
    (h : LinearIndependent s.BQ z) (g : ∀ i, z i ∈ s.L) :
    LinearIndependent s.wideAll z := by
  classical
  apply li_subfield.mpr
  intro x hx e
  choose f hf using fun i => s.wideAll_iff.mp (hx i)
  let R := Finset.univ.biUnion f
  have sub : ∀ i, x i ∈ s.wide R := fun i => s.wide_mono
    (Finset.subset_biUnion_of_mem f (Finset.mem_univ i)) (hf i)
  exact li_subfield.mp (s.li_wide input (li_mono (s.BQ_le R) h) g) x sub e

end Scale
end Crossings.Arithmetic
