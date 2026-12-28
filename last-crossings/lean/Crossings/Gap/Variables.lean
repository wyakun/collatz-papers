module
public import Crossings.Gap.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

variable {I : Type} [Fintype I]

/-- The weight vectors give a concrete realization of the group Γ in §3. -/
def vec (g : Lˣ) : V → ℝ := fun v => D.w v (g : L)

theorem vec_prod (g : I → Lˣ) (c : I → ℤ) :
    D.vec (∏ i, (g i)^c i) = ∑ i, (c i : ℚ) • D.vec (g i) := by
  funext v
  have h : (↑(∏ i, (g i)^c i) : L) = ∏ i, (g i : L)^c i := by
    simp
  unfold vec
  rw [Finset.sum_apply,h,D.w_prod _ _ _ (fun i _ => zpow_ne_zero _ (g i).ne_zero)]
  simp only [Pi.smul_apply,Rat.smul_def,Rat.cast_intCast,D.w_zpow]

omit [Fintype I] in
theorem vec_independent (g : I → Lˣ) (hg : ∀ i, g i ∈ D.G)
    (hi : Injective (D.vec ∘ g)) : LinearIndependent K (fun i => (g i : L)) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  exact D.independent s (fun i => g i) (fun i => hg i) (hi.comp Subtype.val_injective)

theorem vec_prod_inj {g : I → Lˣ} (hi : LinearIndependent ℚ (D.vec ∘ g)) :
    Injective (fun c : I → ℤ => D.vec (∏ i, (g i)^c i)) := by
  intro a b h
  change D.vec _ = D.vec _ at h
  rw [D.vec_prod,D.vec_prod] at h
  have equal : ∑ i, ((a i : ℚ) - (b i : ℚ)) • (D.vec ∘ g) i = 0 := by
    simp only [Function.comp_apply,sub_smul,Finset.sum_sub_distrib,h,sub_self]
  funext i
  exact_mod_cast sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hi) _ equal i)

theorem algebraic_independent {g : I → Lˣ} (hg : ∀ i, g i ∈ D.G)
    (hi : LinearIndependent ℚ (D.vec ∘ g)) :
    AlgebraicIndependent K (fun i => (g i : L)) := by
  let z := fun a : I →₀ ℕ => ∏ i, (g i)^(a i : ℤ)
  have inj : Injective (D.vec ∘ z) := by
    intro a b e
    have eq : (fun i => (a i : ℤ)) = (fun i => (b i : ℤ)) := D.vec_prod_inj hi e
    ext i
    exact_mod_cast congrFun eq i
  have mem : ∀ a, z a ∈ D.G := fun _ => D.G.prod_mem fun i _ => D.G.zpow_mem (hg i) _
  let F := (MvPolynomial.aeval (R := K) (fun i => (g i : L))).toLinearMap
  let b := MvPolynomial.basisMonomials I K
  have eq : b.constr K (fun i => (z i : L)) = F := by
    refine b.constr_eq K fun a => ?_
    simp only [F,b,z,MvPolynomial.coe_basisMonomials,AlgHom.toLinearMap_apply,
      MvPolynomial.aeval_monomial,map_one,one_mul,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp
  have h : Injective (b.constr K (fun i => (z i : L))) :=
    b.injective_constr_of_linearIndependent (D.vec_independent z mem inj)
  rw [eq] at h
  exact algebraicIndependent_iff_injective_aeval.mpr h


private theorem denominators {J : Type} [Fintype J] (c : J → I → ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ a : J → I → ℤ, ∀ j i, (a j i : ℚ) = N * c j i := by
  let N := ∏ j, ∏ i, (c j i).den
  have nz : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    Finset.prod_ne_zero_iff.mpr fun i _ => Rat.den_ne_zero _
  have h (j : J) (i : I) : ∃ m : ℤ, (m : ℚ) = N * c j i := by
    have dvd : (c j i).den ∣ N :=
      (Finset.dvd_prod_of_mem (fun i => (c j i).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun j => ∏ i, (c j i).den) (Finset.mem_univ j))
    obtain ⟨k,hk⟩ := dvd
    refine ⟨k * (c j i).num, ?_⟩
    have hn : ((c j i).den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_ne_zero (c j i)
    rw [hk, Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    calc
      _ = ((c j i).den : ℚ) * k * ((c j i).num / (c j i).den : ℚ) := by field_simp
      _ = _ := by rw [Rat.num_div_den]
  choose a ha using h
  exact ⟨N,nz,a,ha⟩

theorem refine_frame {J : Type} [Fintype J] (f : J → Lˣ) (hf : ∀ j, f j ∈ D.G) :
    ∃ (I : Type) (_ : Fintype I) (g : I → Lˣ), (∀ i, g i ∈ D.G) ∧
      LinearIndependent ℚ (D.vec ∘ g) ∧
      ∀ j, (f j : L) ∈ IntermediateField.adjoin K (range fun i => (g i : L)) := by
  obtain ⟨I,b,hb,hspan,hli⟩ := exists_linearIndependent' ℚ (D.vec ∘ f)
  let _ : Fintype I := Fintype.ofInjective b hb
  have hc (j : J) : ∃ c : I → ℚ, ∑ i, c i • ((D.vec ∘ f) ∘ b) i = D.vec (f j) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    rw [hspan]
    exact Submodule.subset_span ⟨j,rfl⟩
  choose c hc using hc
  obtain ⟨N,hN,a,ha⟩ := denominators c
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  choose g hg he using fun i => D.divisible _ (hf (b i)) N hN
  have eq (i : I) : D.vec (g i) = (N:ℚ)⁻¹ • D.vec (f (b i)) := by
    funext v
    have hm := he i v
    simp only [vec,Pi.smul_apply,Rat.smul_def,Rat.cast_inv,Rat.cast_natCast,← hm]
    field_simp
  refine ⟨I,inferInstance,g,hg,?_,?_⟩
  · convert hli.units_smul (fun _ => Units.mk0 (N:ℚ)⁻¹ (inv_ne_zero hn)) using 1
    exact funext eq
  intro j
  have hv : D.vec (f j) = D.vec (∏ i, (g i)^a j i) := by
    rw [D.vec_prod,← hc j]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply,eq,ha,smul_smul]
    rw [mul_comm (N:ℚ), mul_assoc, mul_inv_cancel₀ hn, mul_one]
  obtain ⟨u,hu⟩ := D.quotient_small (hf j)
    (D.G.prod_mem fun i _ => D.G.zpow_mem (hg i) (a j i)) (congrFun hv)
  let E := IntermediateField.adjoin K (range fun i => (g i : L))
  rw [hu,Algebra.smul_def]
  refine E.mul_mem (E.algebraMap_mem _) ?_
  rw [show (↑(∏ i, (g i)^a j i) : L) = ∏ i, (g i : L)^a j i by simp]
  exact E.prod_mem fun i _ => E.toSubfield.zpow_mem
    (IntermediateField.subset_adjoin K _ ⟨i,rfl⟩) _

/-- Each finite list in B is contained in a rational function field on
a finite family of independent products. The family may use roots
to clear the denominators of the vector coordinates. -/
theorem lifts (s : Finset L) (hs : ∀ x ∈ s, x ∈ D.B) :
    ∃ (I : Type) (_ : Fintype I) (g : I → Lˣ), (∀ i, g i ∈ D.G) ∧
      LinearIndependent ℚ (D.vec ∘ g) ∧
      ∀ x ∈ s, x ∈ IntermediateField.adjoin K (range fun i => (g i : L)) := by
  classical
  rw [D.generate] at hs
  choose T hT mem using fun x : s => IntermediateField.exists_finset_of_mem_adjoin (hs x.val x.property)
  let S := Finset.univ.biUnion T
  have unit (x : S) : ∃ u ∈ D.G, (u : L) = x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp x.property
    exact hT i hi
  choose f hf he using unit
  obtain ⟨I,fi,g,hg,hi,hm⟩ := D.refine_frame f hf
  refine ⟨I,fi,g,hg,hi,?_⟩
  intro x hx
  refine IntermediateField.adjoin_le_iff.mpr ?_ (mem ⟨x,hx⟩)
  intro y hy
  let j : S := ⟨y,Finset.mem_biUnion.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,hy⟩⟩
  change j.val ∈ _
  rw [← he j]
  exact hm j

end Data
end Crossings.Gap

