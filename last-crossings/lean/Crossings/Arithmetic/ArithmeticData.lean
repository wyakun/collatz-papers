module
public import Crossings.Arithmetic.Products
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! The concrete bounded prime-power fields and the data for Section 3. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter External Set

open scoped Topology
namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)


def G : Subgroup s.Lˣ where
  carrier := {g | ∃ P, Pure P (g.val.val)}
  one_mem' := ⟨∅,pure_one _ _⟩
  mul_mem' := by
    rintro x y ⟨P,hp⟩ ⟨R,hr⟩
    exact ⟨P ∪ R,(hp.mono Finset.subset_union_left).mul (hr.mono Finset.subset_union_right)⟩
  inv_mem' := by
    rintro x ⟨P,hp⟩
    refine ⟨P,?_⟩
    simp only [Units.val_inv_eq_inv_val]
    exact hp.inv

def BP (P : Finset Pr) : IntermediateField s.K s.L :=
  IntermediateField.adjoin s.K {x | Pure P x.val}

def B : IntermediateField s.K s.L :=
  IntermediateField.adjoin s.K {x | ∃ P, Pure P x.val}

theorem B_gen : s.B = IntermediateField.adjoin s.K {x | ∃ g ∈ s.G, (g : s.L) = x} := by
  unfold B
  congr 1
  ext x
  constructor
  · rintro ⟨P,h⟩
    have e : x ≠ 0 := fun w => h.nz (congrArg Subtype.val w)
    exact ⟨Units.mk0 x e,⟨P,h⟩,rfl⟩
  · rintro ⟨g,h,rfl⟩
    exact h

theorem pure_mem {P : Finset Pr} {x : s.L} (h : Pure P x.val) : x ∈ s.BP P :=
  IntermediateField.subset_adjoin _ _ h

theorem BP_mono {P R : Finset Pr} (sub : P ⊆ R) : s.BP P ≤ s.BP R :=
  IntermediateField.adjoin_le_iff.mpr fun _ h => s.pure_mem (Pure.mono h sub)

theorem BP_le (P : Finset Pr) : s.BP P ≤ s.B :=
  IntermediateField.adjoin_le_iff.mpr fun _ h => IntermediateField.subset_adjoin _ _ ⟨P,h⟩

theorem B_pure {P : Finset Pr} {x : s.L} (h : Pure P x.val) : x ∈ s.B :=
  s.BP_le P (s.pure_mem h)

def powers (P : Finset Pr) : Set s.L :=
  {x | ∃ p ∈ P, ∃ a : ℕ → ℤ, s.Bdd (fun n => |(a n:ℝ)|) ∧ x.val = pwr U p a}

/-- Equivalence with the single-prime generators of the paper,
including the bound on each exponent after collecting like primes. -/
theorem BP_eq (P : Finset Pr) : s.BP P = IntermediateField.adjoin s.K (s.powers P) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨a,ha⟩
    have h : seq U (prodRat P a) ∈ s.L := ha.symm ▸ x.property
    let f := fun p : P => (⟨pwr U p.val (a p.val),s.pure_factor a h p.property⟩ : s.L)
    have e : ∏ p : P, f p = x := by
      apply Subtype.ext
      rw [←ha,seq_prodRat,←Finset.prod_attach P (fun p => pwr U p (a p))]
      exact map_prod s.L.subtype f Finset.univ
    rw [← e]
    apply IntermediateField.prod_mem
    intro p _
    exact IntermediateField.subset_adjoin _ _
      ⟨p.val,p.property,a p.val,(s.pwr_iff ..).mp (f p).property,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨p,hp,a,_,ha⟩
    apply s.pure_mem
    rw [ha]
    exact pure_pwr _ hp _

theorem common_primes {I : Type*} [Fintype I] (g : I → s.Lˣ) (h : ∀ i, g i ∈ s.G) :
    ∃ P, ∀ i, Pure P (g i).val.val := by
  classical
  choose f hf using (show ∀ i, ∃ P, Pure P (g i).val.val from h)
  exact ⟨Finset.univ.biUnion f,fun i => (hf i).mono
    (Finset.subset_biUnion_of_mem f (Finset.mem_univ i))⟩

/-- The full arithmetic input of Section 3 instantiated in the rational
ultrapower. Its sole argument in addition to the scale is Schlickewei. -/
def data (input : Schlickewei) : Gap.Data s.K s.L Place where
  O := s.O
  G := s.G
  B := s.B
  w := s.w
  e := s.e
  generate := s.B_gen
  w_zero := s.w_zero
  w_mul v _ _ := s.w_mul v
  w_add v _ _ := s.w_add v
  w_const v a := s.w_small v a.property
  summable := s.summable
  e_nonneg := s.e_nonneg
  e_mul := s.e_mul
  e_eq_zero _ := Iff.rfl
  e_inv _ h := s.e_inv h
  integral _ := s.integral
  small x h a := ⟨⟨x,s.zero_rates h a⟩,rfl⟩
  closed x h := ⟨⟨x,s.closed h⟩,rfl⟩
  units := by
    rintro g ⟨P,h⟩
    exact (s.pure_su (z := g.val) h).mem
  divisible := by
    rintro g ⟨P,h⟩ n hn
    obtain ⟨y,k,b⟩ := s.divide_pure g.val h n hn
    have e : y ≠ 0 := fun p => k.nz (congrArg Subtype.val p)
    exact ⟨Units.mk0 y e,⟨P,k⟩,b⟩
  independent := by
    intro I _ g h sep
    obtain ⟨P,hP⟩ := s.common_primes g h
    exact s.units_li input (inf_mem P) (fun i => s.pure_su (z := (g i).val) (hP i))
      (fun i => (g i).ne_zero) sep
  basis_bound := by
    intro I _ x hx b hb hs
    exact s.basis_bound input x hx b hb hs

theorem B_iff {x : s.L} : x ∈ s.B ↔ ∃ P, x ∈ s.BP P := by
  constructor
  · intro h
    unfold B at h
    induction h using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨P,hP⟩ := hx
      exact ⟨P,s.pure_mem hP⟩
    | algebraMap x => exact ⟨∅,(s.BP ∅).algebraMap_mem x⟩
    | inv _ _ ih =>
      obtain ⟨P,hP⟩ := ih
      exact ⟨P,(s.BP P).inv_mem hP⟩
    | add x y _ _ ih jh =>
      obtain ⟨P,hP⟩ := ih
      obtain ⟨R,hR⟩ := jh
      exact ⟨P ∪ R,(s.BP _).add_mem (s.BP_mono Finset.subset_union_left hP)
        (s.BP_mono Finset.subset_union_right hR)⟩
    | mul x y _ _ ih jh =>
      obtain ⟨P,hP⟩ := ih
      obtain ⟨R,hR⟩ := jh
      exact ⟨P ∪ R,(s.BP _).mul_mem (s.BP_mono Finset.subset_union_left hP)
        (s.BP_mono Finset.subset_union_right hR)⟩
  · rintro ⟨P,h⟩
    exact s.BP_le P h

end Scale
end Crossings.Arithmetic
