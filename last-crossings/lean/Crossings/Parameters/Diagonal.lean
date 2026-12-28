module
public import Crossings.Arithmetic.Transfer
public import Mathlib.Order.Filter.CountableInter

/-! A countably complete filter of diagonal choices for iterated ultralimits. -/
@[expose] public section
noncomputable section
namespace Crossings.Parameters
open Filter Set Arithmetic

open scoped Topology
variable {U : Ultrafilter ℕ}


/-- Select one index per row. Each one of the countably many constraints
is then satisfied on a set in U, which can depend on the constraint. -/
theorem choose_rows (cof : (U : Filter ℕ) ≤ atTop) (r : ℕ → ℕ → ℕ → Prop)
    (h : ∀ i, ∀ᶠ m in (U : Filter ℕ), ∀ᶠ n in (U : Filter ℕ), r i m n) :
    ∃ d : ℕ → ℕ, ∀ i, ∀ᶠ n in (U : Filter ℕ), r i (d n) n := by
  classical
  let ok := fun n k => ∃ m, ∀ i ∈ Finset.range k, r i m n
  have a (k : ℕ) : ∀ᶠ n in (U : Filter ℕ), ok n k := by
    obtain ⟨m,hm⟩ := ((eventually_all_finset (Finset.range k)).mpr
      (fun i _ => h i)).exists
    exact ((eventually_all_finset (Finset.range k)).mpr hm).mono fun _ g => ⟨m,g⟩
  let k := fun n => Nat.findGreatest (ok n) n
  have e (n : ℕ) : ok n (k n) :=
    Nat.findGreatest_spec (Nat.zero_le n) ⟨0,by simp⟩
  choose d hd using e
  refine ⟨d,?_⟩
  intro i
  filter_upwards [a (i+1),(eventually_ge_atTop (i+1)).filter_mono cof] with n hn gn
  exact hd n i (Finset.mem_range.mpr (Nat.le_findGreatest gn hn))

def tests (U : Ultrafilter ℕ) : Set (Set (ℕ → ℕ)) :=
  {s | ∃ r : ℕ → ℕ → Prop, (∀ᶠ m in (U : Filter ℕ), ∀ᶠ n in (U : Filter ℕ), r m n) ∧
    s = {d | ∀ᶠ n in (U : Filter ℕ), r (d n) n}}

abbrev choices (U : Ultrafilter ℕ) : Filter (ℕ → ℕ) := countableGenerate (tests U)

theorem choose_event {r : ℕ → ℕ → Prop}
    (h : ∀ᶠ m in (U : Filter ℕ), ∀ᶠ n in (U : Filter ℕ), r m n) :
    ∀ᶠ d in choices U, ∀ᶠ n in (U : Filter ℕ), r (d n) n :=
  CountableGenerateSets.basic ⟨r,h,rfl⟩

theorem good_choices (cof : (U : Filter ℕ) ≤ atTop) : (choices U).NeBot := by
  rw [neBot_iff]
  intro h
  have bad : (∅ : Set (ℕ → ℕ)) ∈ choices U := by rw [h]; simp
  obtain ⟨S,hs,hc,b⟩ := mem_countableGenerate_iff.mp bad
  obtain e|ne := S.eq_empty_or_nonempty
  · simp [e] at b
  obtain ⟨f,hf⟩ := hc.exists_eq_range ne
  rw [hf] at hs b
  have q (i : ℕ) : f i ∈ tests U := hs (mem_range_self _)
  choose r hr er using q
  obtain ⟨d,hd⟩ := choose_rows cof r hr
  apply b (a := d)
  rintro _ ⟨i,rfl⟩
  rw [er i]
  exact hd i

/-- A typical diagonal is a homomorphism on any prescribed countable
collection of field operations. No saturation assumption is used. -/
def diag {A : Type*} (d : ℕ → ℕ) (x : Ultra U (Ultra U A)) : Ultra U A :=
  seq U fun n => rep (rep x (d n)) n

def const (U : Ultrafilter ℕ) (A : Type*) [CommSemiring A] : A →+* Ultra U A :=
  (seqHom U A).comp (Pi.constRingHom ℕ A)

section
variable {A : Type*}

theorem diag_spec {x : Ultra U (Ultra U A)} {f : ℕ → ℕ → A}
    (h : seq U (fun m => seq U (f m)) = x) :
    ∀ᶠ d in choices U, diag d x = seq U (fun n => f (d n) n) := by
  have e : ∀ᶠ m in (U : Filter ℕ), ∀ᶠ n in (U : Filter ℕ),
      rep (rep x m) n = f m n := by
    filter_upwards [rep_eq h] with m hm
    rw [← hm]
    exact rep_seq U _
  exact (choose_event e).mono fun _ a => seq_eq.mpr a

theorem diag_seq (f : ℕ → Ultra U A) :
    ∀ᶠ d in choices U, diag d (seq U f) = seq U (fun n => rep (f (d n)) n) :=
  diag_spec (f := fun m => rep (f m)) (by simp)

theorem diag_fixed [CommSemiring A] (x : Ultra U A) :
    ∀ᶠ d in choices U, diag d (const U _ x) = x := by
  simpa only [seq_rep] using! diag_seq (U := U) (fun _ => x)

end

section
variable {A : Type*} [Field A]

theorem diag_add (x y : Ultra U (Ultra U A)) :
    ∀ᶠ d in choices U, diag d (x+y) = diag d x + diag d y := by
  apply diag_spec (f := fun m n => rep (rep x m) n + rep (rep y m) n)
  change seq U (fun m => seq U (rep (rep x m)) + seq U (rep (rep y m))) = _
  simp only [seq_rep]
  exact congrArg₂ (· + ·) (seq_rep x) (seq_rep y)

theorem diag_mul (x y : Ultra U (Ultra U A)) :
    ∀ᶠ d in choices U, diag d (x*y) = diag d x * diag d y := by
  apply diag_spec (f := fun m n => rep (rep x m) n * rep (rep y m) n)
  change seq U (fun m => seq U (rep (rep x m)) * seq U (rep (rep y m))) = _
  simp only [seq_rep]
  exact congrArg₂ (· * ·) (seq_rep x) (seq_rep y)

theorem diag_neg (x : Ultra U (Ultra U A)) :
    ∀ᶠ d in choices U, diag d (-x) = -diag d x := by
  apply diag_spec (f := fun m n => -rep (rep x m) n)
  change seq U (fun m => -(seq U (rep (rep x m)))) = _
  simp only [seq_rep]
  exact congrArg (-·) (seq_rep x)

theorem diag_inv (x : Ultra U (Ultra U A)) :
    ∀ᶠ d in choices U, diag d x⁻¹ = (diag d x)⁻¹ := by
  apply diag_spec (f := fun m n => (rep (rep x m) n)⁻¹)
  change seq U (fun m => (seq U (rep (rep x m)))⁻¹) = _
  simp only [seq_rep]
  exact congrArg (·⁻¹) (seq_rep x)

theorem diag_zero :
    ∀ᶠ d in choices U, diag d (0 : Ultra U (Ultra U A)) = 0 :=
  diag_fixed 0

theorem diag_one :
    ∀ᶠ d in choices U, diag d (1 : Ultra U (Ultra U A)) = 1 :=
  diag_fixed 1

theorem diag_nz {x : Ultra U (Ultra U A)} (h : x ≠ 0) :
    ∀ᶠ d in choices U, diag d x ≠ 0 := by
  filter_upwards [diag_mul x x⁻¹,diag_one (U := U) (A := A)] with d e a
  rw [mul_inv_cancel₀ h,a] at e
  exact fun b => one_ne_zero (e.trans (by rw [b,zero_mul]))

theorem diag_sum {ι : Type*} (t : Finset ι) (x : ι → Ultra U (Ultra U A)) :
    ∀ᶠ d in choices U, diag d (∑ i ∈ t, x i) = ∑ i ∈ t, diag d (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using diag_zero (U := U) (A := A)
  | @insert i t hi ih =>
    filter_upwards [ih,diag_add (x i) (∑ j ∈ t, x j)] with d a b
    rw [Finset.sum_insert hi,Finset.sum_insert hi,b,a]

/-- Elements whose typical diagonals belong to the given first-level field. -/
def LF (F : Subfield (Ultra U A)) : Subfield (Ultra U (Ultra U A)) where
  carrier := {x | ∀ᶠ d in choices U, diag d x ∈ F}
  zero_mem' := (diag_zero (A := A) (U := U)).mono fun _ h => by rw [h]; exact F.zero_mem
  one_mem' := (diag_one (A := A) (U := U)).mono fun _ h => by rw [h]; exact F.one_mem
  neg_mem' := by
    intro x hx
    filter_upwards [hx,diag_neg x] with d g h
    rw [h]
    exact F.neg_mem g
  inv_mem' := by
    intro x hx
    filter_upwards [hx,diag_inv x] with d g h
    rw [h]
    exact F.inv_mem g
  mul_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy,diag_mul x y] with d g k h
    rw [h]
    exact F.mul_mem g k
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy,diag_add x y] with d g k h
    rw [h]
    exact F.add_mem g k

theorem mem_LF {x : Ultra U (Ultra U A)} {F : Subfield (Ultra U A)} :
    x ∈ LF F ↔ ∀ᶠ d in choices U, diag d x ∈ F := Iff.rfl

theorem LF_mono {F G : Subfield (Ultra U A)} (e : F ≤ G) : LF F ≤ LF G :=
  fun _ h => (mem_LF.mp h).mono fun _ a => e a

theorem LF_const {F : Subfield (Ultra U A)} {x : Ultra U A} (h : x ∈ F) :
    const U _ x ∈ LF F :=
  (diag_fixed x).mono fun _ e => e.symm ▸ h


theorem diag_li (cof : (U : Filter ℕ) ≤ atTop) {I : Type*} [Fintype I]
    {F : Subfield (Ultra U A)} {x : I → Ultra U A} (h : LinearIndependent F x) :
    LinearIndependent (LF F) (const U _ ∘ x) := by
  have := good_choices cof
  apply li_subfield.mpr
  intro a ha e i
  by_contra ne
  have g (j : I) : ∀ᶠ d in choices U, diag d (a j) ∈ F ∧
      diag d (a j * const U _ (x j)) = diag d (a j) * x j := by
    filter_upwards [mem_LF.mp (ha j),diag_fixed (x j),diag_mul (a j) (const U _ (x j))]
      with d hd ex ea
    exact ⟨hd,by rw [ea,ex]⟩
  obtain ⟨d,p,n,q,r⟩ := ((eventually_all.mpr g).and ((diag_nz ne).and
    ((diag_sum Finset.univ fun j => a j * const U _ (x j)).and (diag_zero (A := A))))).exists
  apply n
  apply li_subfield.mp h (fun j => diag d (a j)) (fun j => (p j).1) _ i
  simp only [Function.comp_apply] at e
  rw [← Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => (p j).2),← q,e,r]

theorem diag_ai (cof : (U : Filter ℕ) ≤ atTop) {I : Type*}
    {F : Subfield (Ultra U A)} {x : I → Ultra U A} (h : AlgebraicIndependent F x) :
    AlgebraicIndependent (LF F) (const U _ ∘ x) := by
  rw [ai_iff,linearIndependent_iff_finset_linearIndependent] at h ⊢
  intro t
  simpa only [Function.comp_def,Finsupp.prod,map_prod,map_pow] using diag_li cof (h t)

end

end Crossings.Parameters
