module
public import Crossings.Gap.Weights
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open MvPolynomial
variable {I : Type} [Fintype I]

/-- Laurent monomials in the selected products, with integral exponents. -/
def laurentMon (g : I → Lˣ) (a : I → ℤ) : L := ∏ i, (g i : L) ^ a i

theorem laurentMon_unit (g : I → Lˣ) (a : I → ℤ) :
    laurentMon g a = (↑(∏ i, (g i)^a i) : L) := by simp [laurentMon]

theorem laurentMon_independent {g : I → Lˣ} (hg : ∀ i, g i ∈ D.G)
    (hi : LinearIndependent ℚ (D.vec ∘ g)) : LinearIndependent K (laurentMon g) := by
  have eq : laurentMon g = (fun a : I → ℤ => (↑(∏ i, (g i)^a i) : L)) :=
    funext (laurentMon_unit g)
  rw [eq]
  exact D.vec_independent _ (fun a => D.G.prod_mem fun i _ => D.G.zpow_mem (hg i) _) (D.vec_prod_inj hi)

theorem laurentMon_product {g : I → Lˣ} (hg : ∀ i, g i ∈ D.G) :
    range (laurentMon g) ⊆ D.products := by
  rintro _ ⟨a,rfl⟩
  exact ⟨_, D.G.prod_mem fun i _ => D.G.zpow_mem (hg i) (a i), (laurentMon_unit g a).symm⟩

theorem mon_div_mon (g : I → Lˣ) (a b : I →₀ ℕ) :
    mon (fun i => (g i : L)) a / mon (fun i => (g i : L)) b =
      laurentMon g (fun i => (a i : ℤ) - b i) := by
  simp [laurentMon,mon,zpow_sub₀ (Units.ne_zero _), Finset.prod_div_distrib]

theorem w_option {g : I → Lˣ} {z : L} (hz : z ≠ 0) (v : V)
    (j : ℕ) (a : I →₀ ℕ) :
    D.w v (mon (fun i => i.elim z (fun k => (g k : L))) (a.optionElim j)) =
    (j : ℝ) * D.w v z + D.w v (mon (fun i => (g i : L)) a) := by
  have eq : mon (fun i => i.elim z (fun k => (g k : L))) (a.optionElim j) =
      z^j * mon (fun i => (g i : L)) a := by simp [mon,Fintype.prod_option]
  rw [eq, D.w_mul _ _ _ (pow_ne_zero _ hz) (mon_ne_zero (fun i => (g i).ne_zero) _),D.w_pow]

theorem mon_unique {g : I → Lˣ} (hi : LinearIndependent ℚ (D.vec ∘ g))
    {a b : I →₀ ℕ}
    (hw : ∀ v, D.w v (mon (fun i => (g i : L)) a) = D.w v (mon (fun i => (g i : L)) b)) :
    a = b := by
  have eq : (fun i => (a i : ℤ)) = (fun i => (b i : ℤ)) := by
    apply D.vec_prod_inj hi
    funext v
    simpa [vec,mon] using hw v
  ext i
  exact_mod_cast congrFun eq i

private theorem laurent_div_lead (g : I → Lˣ) (a : I →₀ ℕ)
    (c : K) (Q : MvPolynomial I K) :
    aeval (fun i => (g i : L)) Q / (c • mon (fun i => (g i : L)) a) ∈
    Submodule.span K (range (laurentMon g)) := by
  rw [eval_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Submodule.sum_mem
  intro b _
  have eq : Q.coeff b • mon (fun i => (g i : L)) b / (c • mon (fun i => (g i : L)) a) =
      (Q.coeff b / c) • (mon (fun i => (g i : L)) b / mon (fun i => (g i : L)) a) := by
    simp only [Algebra.smul_def,map_div₀, div_mul_div_comm]
  rw [← div_eq_mul_inv,eq,mon_div_mon]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))

private theorem eval_weight (v : V) (x : I → L) (Q : MvPolynomial I K)
    {r : ℝ} (hw : ∀ a ∈ Q.support, r ≤ D.w v (mon x a)) (hne : aeval x Q ≠ 0) :
    r ≤ D.w v (aeval x Q) := by
  rw [eval_sum] at hne ⊢
  refine D.w_sum _ _ _ ?_ hne
  intro a ha _
  rw [D.w_smul v (mem_support_iff.mp ha)]
  exact hw _ ha

/-- Integral dependence for a fixed rational function field. This
simultaneously gives the Laurent representation and all weight bounds. -/
theorem frame_coeff {g : I → Lˣ} (hg : ∀ i, g i ∈ D.G)
    (hi : LinearIndependent ℚ (D.vec ∘ g)) {z : L} (hz : z ≠ 0) (ho : z ∈ D.O)
    (hint : IsIntegral (IntermediateField.adjoin K (range fun i => (g i : L))) z)
    (j : ℕ) :
    let p := minpoly (IntermediateField.adjoin K (range fun i => (g i : L))) z
    (p.coeff j : L) ∈ Submodule.span K (range (laurentMon g)) ∧
      ((p.coeff j : L) ≠ 0 → ∀ v, ((p.natDegree : ℝ) - j) * D.w v z ≤ D.w v (p.coeff j : L)) := by
  classical
  let x := fun i => (g i : L)
  let F := IntermediateField.adjoin K (range x)
  let b := (minpoly F z).natDegree
  obtain ⟨P,_,ker,deg,A,hn,eq⟩ := frame_polynomial (D.algebraic_independent hg hi) hint
  let Q := fun j => (optionEquivLeft K I P).coeff j
  have htop : aeval x (Q b) = A := by
    rw [eq,(minpoly.monic hint).coeff_natDegree]
    simp
  have hne : Q b ≠ 0 := by
    intro h
    exact hn (by rw [← htop,h,map_zero])
  obtain ⟨p,hp⟩ := support_nonempty.mpr hne
  have lower (a : I →₀ ℕ) (ha : a ∈ (Q b).support)
      (r : ℕ) (t : I →₀ ℕ) (ht : t ∈ (Q r).support) (v : V) :
      (b : ℝ) * D.w v z + D.w v (mon x a) ≤ (r : ℝ) * D.w v z + D.w v (mon x t) := by
    have m := D.top_minimum hg hz ho ker ((mem_support_coeff_optionEquivLeft K).mp ha)
      (by rw [Finsupp.optionElim_apply_none,deg]) v ((mem_support_coeff_optionEquivLeft K).mp ht)
    rw [D.w_option hz, D.w_option hz] at m
    exact m
  have unique (a : I →₀ ℕ) (ha : a ∈ (Q b).support) : a = p :=
    D.mon_unique hi fun v => by linarith [lower a ha b p hp v,lower p hp b a ha v]
  have he : A = (Q b).coeff p • mon x p := by
    rw [← htop,eval_sum,Finset.sum_eq_single_of_mem p hp]
    exact fun a ha ne => (ne (unique a ha)).elim
  have hval : aeval x (Q j) = A * ((minpoly F z).coeff j : L) := eq j
  constructor
  · rw [← mul_div_cancel_left₀ ((minpoly F z).coeff j : L) hn,← hval,he]
    exact laurent_div_lead g p _ _
  intro h v
  have hv : D.w v A = D.w v (mon x p) := by rw [he,D.w_smul v (mem_support_iff.mp hp)]
  have bound : ((b : ℝ) - j) * D.w v z + D.w v A ≤ D.w v (aeval x (Q j)) := by
    refine D.eval_weight v x _ ?_ (hval ▸ mul_ne_zero hn h)
    intro t ht
    rw [hv]
    linarith [lower p hp j t ht v]
  rw [hval,D.w_mul v _ _ hn h,add_comm] at bound
  exact le_of_add_le_add_left bound

/-- Intersection with a finite-variable subfield is the Laurent ring. -/
theorem frame_laurent {g : I → Lˣ} (hg : ∀ i, g i ∈ D.G)
    (hi : LinearIndependent ℚ (D.vec ∘ g)) {z : L}
    (hf : z ∈ IntermediateField.adjoin K (range fun i => (g i : L))) (ho : z ∈ D.O) :
    z ∈ Submodule.span K (range (laurentMon g)) := by
  by_cases hz : z = 0
  · rw [hz]
    exact Submodule.zero_mem _
  let F := IntermediateField.adjoin K (range fun i => (g i : L))
  let y : F := ⟨z,hf⟩
  have he := D.frame_coeff hg hi hz ho (isIntegral_algebraMap (x := y)) 0
  have eq : minpoly F z = Polynomial.X - Polynomial.C y := minpoly.eq_X_sub_C L y
  have hneg : -z ∈ Submodule.span K (range (laurentMon g)) := by
    have h := he.1
    rw [eq] at h
    simpa using h
  simpa using (Submodule.neg_mem _ hneg)

theorem span_products_le : Submodule.span K D.products ≤ D.O.toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,hg,rfl⟩
  exact D.units _ hg

theorem span_products_base : Submodule.span K D.products ≤ D.B.toSubalgebra.toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,hg,rfl⟩
  exact D.unit_mem hg

/-- Lemma 3.1, first assertion. -/
theorem base_iff {z : L} :
    z ∈ D.B ∧ z ∈ D.O ↔ z ∈ Submodule.span K D.products := by
  constructor
  · rintro ⟨hb,ho⟩
    classical
    obtain ⟨I,fi,g,hg,hi,h⟩ := D.lifts {z} (by simpa)
    exact Submodule.span_mono (D.laurentMon_product hg)
      (D.frame_laurent hg hi (h _ (Finset.mem_singleton_self z)) ho)
  exact fun h => ⟨D.span_products_base h,D.span_products_le h⟩

/-- Lemma 3.1, second assertion, with the stronger coefficient estimate. -/
theorem minpoly_coeff {z : L} (hz : IsAlgebraic D.B z) (ho : z ∈ D.O) (j : ℕ) :
    let p := minpoly D.B z
    (p.coeff j : L) ∈ D.O ∧
      ((p.coeff j : L) ≠ 0 → ∀ v, ((p.natDegree : ℝ) - j) * D.w v z ≤ D.w v (p.coeff j : L)) := by
  by_cases hn : z = 0
  · subst z
    by_cases hj : 1 = j
    · subst j
      simp [minpoly.zero,D.w_zero,D.O.one_mem]
    simp [minpoly.zero,Polynomial.coeff_X,hj,D.O.zero_mem]
  obtain ⟨I,fi,g,hg,hi,h,hint,eq⟩ := D.frame_minpoly hz.isIntegral
  have he := D.frame_coeff hg hi hn ho hint j
  dsimp only
  rw [← eq, Polynomial.coeff_map, Polynomial.natDegree_map_eq_of_injective
    (IntermediateField.inclusion h).toRingHom.injective]
  exact ⟨D.span_products_le (Submodule.span_mono (D.laurentMon_product hg) he.1),he.2⟩

end Data
end Crossings.Gap

