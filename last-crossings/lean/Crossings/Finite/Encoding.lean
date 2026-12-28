module
public import Crossings.Finite.Criterion
public import Crossings.Finite.Random
public import Crossings.Finite.RunSpeed
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Fintype.EquivFin

/-! Equivalence of the slot encoding with the multi-index tests of §1.
Here common parameters are presented as a vector in ℂ^s. Polynomial
nonvanishing is checked after substituting that vector. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

variable {ι : Type*} [Fintype ι] {k d M s : ℕ} {h : ℝ}
    {P : Finset Nat.Primes} {B : Finset ℂ}

def shared (b : Fin s → ℂ) : Finset ℂ := univ.image b

theorem shared_card (b : Fin s → ℂ) : (shared b).card ≤ s :=
  card_image_le.trans (by simp)

theorem shared_cover (p : B.card ≤ s) : ∃ b : Fin s → ℂ, B ⊆ shared b := by
  let e := Fintype.equivFin ↥B
  have size : Fintype.card ↥B ≤ s := by simpa using p
  let b (i : Fin s) := if u : i.val < Fintype.card ↥B then
    ((e.symm ⟨i.val,u⟩).val:ℂ) else 1
  refine ⟨b,?_⟩
  intro z hz
  let j := e ⟨z,hz⟩
  refine mem_image.mpr ⟨⟨j.val,j.isLt.trans_le size⟩,mem_univ _,?_⟩
  simp only [b,dite_eq_left j.isLt,Fin.eta]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨z,hz⟩)

section Packing

def addIndex (a : ι → ℕ) (i : ι) (j : ι) := if j=i then a j + 1 else a j

theorem addIndex_sum (a : ι → ℕ) (i : ι) :
    ∑ j, addIndex a i j = ∑ j, a j + 1 := by
  have e (j : ι) : addIndex a i j = a j + if j=i then 1 else 0 := by
    simp [addIndex,apply_ite]
  simp [e,sum_add_distrib]

theorem addIndex_prod (a : ι → ℕ) (i : ι) (Y : ι → ℂ) :
    ∏ j, Y j ^ addIndex a i j = Y i * ∏ j, Y j ^ a j := by
  have e (j : ι) : Y j ^ addIndex a i j = (if j=i then Y j else 1) * Y j ^ a j := by
    unfold addIndex
    split <;> simp [pow_succ']
  simp only [e,prod_mul_distrib]
  simp

theorem unpack (v : Fin d → Option ι) :
    ∃ a : ι → ℕ, ∑ j, a j ≤ d ∧
      ∀ Y : ι → ℂ, ∏ j, (v j).elim 1 Y = ∏ i, Y i ^ a i := by
  induction d with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨a,l,e⟩ := ih (fun j => v j.succ)
    cases h0 : v 0 with
    | none =>
      refine ⟨a,l.trans (Nat.le_succ _),?_⟩
      intro Y
      rw [Fin.prod_univ_succ,h0,Option.elim_none,one_mul,e]
    | some i =>
      refine ⟨addIndex a i,by rw [addIndex_sum]; omega,?_⟩
      intro Y
      rw [Fin.prod_univ_succ,h0,Option.elim_some,e,addIndex_prod]

theorem pack (a : ι → ℕ) (l : ∑ j, a j ≤ d) :
    ∃ v : Fin d → Option ι, ∀ Y : ι → ℂ, ∏ j, (v j).elim 1 Y = ∏ i, Y i ^ a i := by
  induction d generalizing a with
  | zero =>
    have eq : ∀ i, a i = 0 := fun i =>
      Nat.eq_zero_of_le_zero ((single_le_sum (f:=a) (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans l)
    exact ⟨fun _ => none,by simp [eq]⟩
  | succ d ih =>
    by_cases e : ∀ i, a i = 0
    · exact ⟨fun _ => none,by simp [e]⟩
    push Not at e
    obtain ⟨i,ne⟩ := e
    let c (j : ι) := if j=i then a j-1 else a j
    have eq : a = addIndex c i := by
      funext j
      by_cases h : j=i
      · subst j
        simp [addIndex,c,Nat.sub_add_cancel (Nat.pos_of_ne_zero ne)]
      · simp [addIndex,c,h]
    rw [eq,addIndex_sum] at l
    obtain ⟨v,hv⟩ := ih c (by omega)
    refine ⟨Fin.cons (some i) v,?_⟩
    intro Y
    rw [Fin.prod_univ_succ,eq,addIndex_prod]
    simp [hv]

end Packing

/-- One summand per active index. The active subset has cardinality
at most M. The rational coefficients indexed by it are all nonzero. -/
structure Equation (d M : ℕ) (P : Finset Nat.Primes) (s : ℕ) (ι : Type*) [Fintype ι] where
  active : Finset (Fin M)
  c : Fin M → ℚ
  exp : Fin M → P → ℤ
  α : Fin M → Fin s → ℕ
  δ : Fin M → ι → ℕ
  valid : ∀ t ∈ active, c t ≠ 0
  parameters : ∀ t, ∑ j, α t j ≤ d
  variableDegree : ∀ t, ∑ j, δ t j ≤ d

namespace Equation
open MvPolynomial
variable (E : Equation d M P s ι)

def low (h : ℝ) := ∀ t ∈ E.active, ratHeight (E.c t) ≤ h

def coeff (b : Fin s → ℂ) (t : Fin M) :=
  (E.c t : ℂ) * (∏ p : P, ((p.val.val : ℕ):ℂ) ^ E.exp t p) * ∏ j, b j ^ E.α t j

def poly (b : Fin s → ℂ) : MvPolynomial ι ℂ :=
  ∑ t ∈ E.active, C (E.coeff b t) * ∏ j, X j ^ E.δ t j

theorem eval_poly (b : Fin s → ℂ) (Y : ι → ℂ) :
    eval Y (E.poly b) = ∑ t ∈ E.active, E.coeff b t * ∏ j, Y j ^ E.δ t j := by
  simp [poly,map_sum,map_mul,map_prod]

theorem nonzero {b : Fin s → ℂ} : E.poly b ≠ 0 ↔ ∃ Y, eval Y (E.poly b) ≠ 0 := by
  simp only [Ne,MvPolynomial.funext_iff,map_zero,not_forall]

theorem slots (b : Fin s → ℂ) (hp : 0 ≤ h) (l : E.low h) :
    ∃ T : Test d M P ι, T.admits (shared b) h ∧
      ∀ Y : ι → ℂ, T.value Y = eval Y (E.poly b) := by
  choose pa p using fun t => pack (E.α t) (E.parameters t)
  choose va v using fun t => pack (E.δ t) (E.variableDegree t)
  let T : Test d M P ι := {
    c := fun t => if t ∈ E.active then E.c t else 0
    exp := E.exp
    par := fun t j => (pa t j).elim 1 b
    var := va }
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · intro t
    dsimp [T]
    split
    next u => exact l t u
    next => simpa using hp
  · intro t j
    dsimp [T]
    cases pa t j with
    | none => exact Or.inl rfl
    | some i => exact Or.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  · intro Y
    unfold Test.value
    rw [eval_poly,← sum_subset (s₁:=E.active) (subset_univ _) (by
      intro t _ n
      simp [T,n])]
    exact sum_congr rfl (fun t ht => by simp [T,ht,p t b,v t Y,coeff])

end Equation


open MvPolynomial

theorem Test.equation (T : Test d M P ι) (b : Fin s → ℂ) (adm : T.admits (shared b) h) :
    ∃ E : Equation d M P s ι, E.low h ∧
      ∀ Y : ι → ℂ, T.value Y = eval Y (E.poly b) := by
  have aux (t : Fin M) (j : Fin d) : ∃ r : Option (Fin s), T.par t j = r.elim 1 b := by
    rcases adm.2 t j with e|e
    · exact ⟨none,e⟩
    · obtain ⟨i,_,hi⟩ := mem_image.mp e
      exact ⟨some i,hi.symm⟩
  choose pa pe using aux
  choose α al ae using fun t => unpack (pa t)
  choose δ dl de using fun t => unpack (T.var t)
  let E : Equation d M P s ι := {
    active := univ.filter (fun i => T.c i ≠ 0)
    c := T.c
    exp := T.exp
    α := α
    δ := δ
    valid := fun _ ht => (mem_filter.mp ht).2
    parameters := al
    variableDegree := dl }
  refine ⟨E,fun i _ => adm.1 i,?_⟩
  intro Y
  unfold Test.value
  rw [Equation.eval_poly,← sum_subset (s₁:=E.active) (subset_univ _) (by
    intro t _ n
    have z : T.c t = 0 := by simpa [E] using n
    simp [z])]
  apply sum_congr rfl
  intro t _
  simp only [E,Equation.coeff,pe,ae t b,de t Y]

/-- Exact correspondence between the test in §1 and the predicate
used in the proof. This also verifies the convention for zero padding. -/
theorem bad_iff_equation (b : Fin s → ℂ) (Y : ι → ℂ) (hp : 0 ≤ h) :
    Bad d M P (shared b) h Y ↔
      ∃ E : Equation d M P s ι, E.low h ∧ E.poly b ≠ 0 ∧ eval Y (E.poly b) = 0 := by
  constructor
  · rintro ⟨T,a,e,Z,z⟩
    obtain ⟨E,l,r⟩ := T.equation b a
    exact ⟨E,l,E.nonzero.mpr ⟨Z,by rwa [r] at z⟩,by rwa [r] at e⟩
  · rintro ⟨E,l,n,e⟩
    obtain ⟨T,a,r⟩ := E.slots b hp l
    obtain ⟨Z,z⟩ := E.nonzero.mp n
    exact ⟨T,a,(r Y).trans e,Z,(r Z).trans_ne z⟩


/-- Taking minima over lists of cardinality at most s or over all
s-tuples gives the same answer, even for s = 0. -/
theorem best_vector (s : ℕ) (f : Finset ℂ → ℕ) (a : Antitone f) :
    IsLeast (Set.range (fun b : Fin s → ℂ => f (shared b))) (best s f) := by
  constructor
  · obtain ⟨B,l,h⟩ := best_attained s f
    obtain ⟨b,u⟩ := shared_cover l
    exact ⟨b,le_antisymm ((a u).trans_eq h) (best_le f (shared_card b))⟩
  · rintro _ ⟨b,rfl⟩
    exact best_le f (shared_card b)

theorem Mode.vector_min (m : Mode) (k s : ℕ) (C : Format) (x N : ℕ) (a b β : ℝ) :
    IsLeast (Set.range (fun v : Fin s → ℂ => m.count k C x N a b β (shared v)))
      (best s (m.count k C x N a b β)) := by
  apply best_vector
  intro B B' u
  cases m
  · exact number_mono (fun _ _ h => Levels.mono h u le_rfl)
  · apply number_mono
    intro v _ h
    refine ⟨h.1,h.2.1,?_⟩
    intro j e
    obtain ⟨p,n⟩ := h.2.2 j e
    exact ⟨p,fun z => n (z.mono u le_rfl)⟩
  · exact number_mono (fun _ _ h => Exact.mono h u le_rfl)

theorem share_vector (k s : ℕ) (C : Format) (X : ℕ → Point) (N : ℕ) (D : Finset ℕ)
    (β : ℝ) :
    IsLeast (Set.range (fun v : Fin s → ℂ =>
      scaledCount k C (shared v) X N D β / (D.card:ℝ)^k)) (share k s C X N D β) := by
  have e := best_vector s (fun B => scaledCount k C B X N D β)
    (fun _ _ sub => number_mono (fun _ _ h => Dates.mono h sub (fun _ => le_rfl)))
  constructor
  · obtain ⟨v,u⟩ := e.1
    exact ⟨v,congrArg (fun m : ℕ => (m:ℝ)/(D.card:ℝ)^k) u⟩
  · rintro _ ⟨v,rfl⟩
    exact share_le (shared_card v)


def Tested (d M : ℕ) (P : Finset Nat.Primes) (b : Fin s → ℂ) (h : ℝ) (Y : ι → ℂ) :=
  ∀ E : Equation d M P s ι, E.low h → E.poly b ≠ 0 → eval Y (E.poly b) ≠ 0

theorem passed_iff (b : Fin s → ℂ) (Y : ι → ℂ) (hp : 0 ≤ h) :
    ¬Bad d M P (shared b) h Y ↔ Tested d M P b h Y := by
  rw [bad_iff_equation b Y hp]
  exact ⟨fun n E z u e => n ⟨E,z,u,e⟩,fun p ⟨E,z,u,e⟩ => p E z u e⟩

/-- Every allowed choice is tested, including moves with coincident
destinations. The stronger form additionally requires all such choices
to remain injective. The variable c is exactly the minimum allowance. -/
theorem robust_equations (C : Format) (b : Fin s → ℂ) (X : ℕ → Point)
    (R : ℕ → ℕ → Prop) (H : ℕ → ℝ) (v : Fin k → ℕ)
    {c : ℝ} (cp : 0 ≤ c) (least : IsLeast (Set.range (H ∘ v)) c) :
    Robust C (shared b) X R H v ↔
      Injective v ∧ ∀ j : Fin k → ℕ, (∀ i, R (v i) (j i)) →
      Injective j ∧ Tested C.d C.M C.P b c (states (X ∘ j)) ∧
        Tested C.d C.M ∅ b c (pairs (X ∘ j)) := by
  simp only [← passed_iff _ _ cp]
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u,fun j e => ⟨(h j e).1,?_⟩⟩
    exact (h j e).2 c (fun i => least.2 ⟨i,rfl⟩)
  · rintro ⟨u,h⟩
    obtain ⟨i,e⟩ := least.1
    refine ⟨u,fun j l => ⟨(h j l).1,?_⟩⟩
    intro t caps
    exact Pass.mono (h j l).2 (Subset.refl _) ((caps i).trans_eq e)

theorem minimum_budget {β : ℝ} (bp : 0 ≤ β) (hk : 0 < k)
    (X : ℕ → Point) (v : Fin k → ℕ) :
    ∃ m, 0 ≤ m ∧ IsLeast (Set.range fun i => bits (X (v i)).n) m ∧
      IsLeast (Set.range fun i => β * bits (X (v i)).n) (β*m) := by
  let w (i : Fin k) := bits (X (v i)).n
  obtain ⟨i,_,e⟩ := univ.exists_min_image w ⟨⟨0,hk⟩,mem_univ _⟩
  refine ⟨w i,bits_nonneg _,⟨⟨i,rfl⟩,?_⟩,⟨i,rfl⟩,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact e j (mem_univ _)
  · rintro _ ⟨j,rfl⟩
    exact mul_le_mul_of_nonneg_left (e j (mem_univ _)) bp

end Finite
end Crossings
