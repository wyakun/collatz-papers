module
public import Crossings.Gap.Differentiation

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open Submodule
variable {I : Type} [Fintype I] [DecidableEq I]
  {g : I → Lˣ} {δ : I → Derivation K L L}

theorem euler_monomial (hδ : ∀ i j, δ i (g j : L) = if j = i then (g j : L) else 0)
    (i : I) (a : I → ℤ) :
    δ i (laurentMon g a) = (a i : K) • laurentMon g a := by
  let u := ∏ j, (g j)^a j
  have eq : logDer (δ i) (Additive.ofMul u) = (a i : L) := by
    unfold u
    rw [ofMul_prod,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · change logDer (δ i) (a i • Additive.ofMul (g i)) = _
      rw [map_zsmul]
      change a i • (δ i (g i : L) / (g i : L)) = _
      rw [hδ,ite_eq_left rfl,div_self (g i).ne_zero,zsmul_eq_mul,mul_one]
    intro j _ ne
    change logDer (δ i) (a j • Additive.ofMul (g j)) = _
    rw [map_zsmul]
    change a j • (δ i (g j : L) / (g j : L)) = _
    simp [hδ,ne]
  change δ i (u : L) / (u : L) = _ at eq
  rw [laurentMon_unit,Algebra.smul_def,map_intCast]
  exact (div_eq_iff u.ne_zero).mp eq

omit [Fintype I] in
theorem frame_stable (hδ : ∀ i j, δ i (g j : L) = if j = i then (g j : L) else 0)
    (i : I) {x : L} (hx : x ∈ IntermediateField.adjoin K (range fun i => (g i : L))) :
    δ i x ∈ IntermediateField.adjoin K (range fun i => (g i : L)) := by
  refine derivation_adjoin ?_ hx
  rintro _ ⟨j,rfl⟩
  rw [hδ]
  split
  · exact IntermediateField.subset_adjoin K _ ⟨j,rfl⟩
  · exact zero_mem _

variable [CharZero K]

theorem laurent_constant (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    (hδ : ∀ i j, δ i (g j : L) = if j = i then (g j : L) else 0)
    {x : L} (hx : x ∈ span K (range (laurentMon g))) (hz : ∀ i, δ i x = 0) :
    x ∈ range (algebraMap K L) := by
  classical
  obtain ⟨f,hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  rw [Finsupp.sum] at hf
  have zero (a) (ha : a ∈ f.support) : a = 0 := by
    funext i
    have h := hz i
    rw [← hf,map_sum] at h
    simp only [Derivation.map_smul,euler_monomial hδ,smul_smul] at h
    have he : f a * (a i : K) = 0 :=
      (linearIndependent_iff'.mp (D.laurentMon_independent hg hi) _
        (fun a => f a * (a i : K)) h a ha)
    exact_mod_cast (mul_eq_zero.mp he).resolve_left (Finsupp.mem_support_iff.mp ha)
  refine ⟨f 0,?_⟩
  rw [← hf,Finset.sum_eq_single 0]
  · simp [laurentMon,Algebra.smul_def]
  · exact fun a ha ne => (ne (zero a ha)).elim
  · intro hn
    simp [Finsupp.notMem_support_iff.mp hn]

/-- The joint constants in the integral part of the algebraic extension
belong to K. We use the Laurent form of the coefficients, so there is
no need to identify the constants of the whole rational function field. -/
theorem algebraic_constant (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    (hδ : ∀ i j, δ i (g j : L) = if j = i then (g j : L) else 0)
    {x : L} (hx : IsAlgebraic (IntermediateField.adjoin K (range fun i => (g i : L))) x)
    (ho : x ∈ D.O) (hz : ∀ i, δ i x = 0) : x ∈ range (algebraMap K L) := by
  by_cases h0 : x = 0
  · exact ⟨0,by rw [h0,map_zero]⟩
  let F := IntermediateField.adjoin K (range fun i => (g i : L))
  have hc (i : I) (c : F) : ∃ b, δ i (algebraMap F L c) = algebraMap F L b :=
    ⟨⟨_, frame_stable hδ i c.property⟩,rfl⟩
  have lift : minpoly F x ∈ Polynomial.lifts (algebraMap K F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    obtain ⟨c,he⟩ := D.laurent_constant hg hi hδ (D.frame_coeff hg hi h0 ho hx.isIntegral j).1
      (fun i => diff_constant_coeff (δ i) (hc i) hx (hz i) j)
    exact ⟨c,Subtype.ext he⟩
  obtain ⟨q,(hq : q.map (algebraMap K F) = minpoly F x)⟩ := lift
  refine D.closed _ (isAlgebraic_iff_isIntegral.mpr ⟨q,Polynomial.monic_map_iff.mp
    (hq.symm ▸ minpoly.monic hx.isIntegral),?_⟩)
  change Polynomial.aeval x q = 0
  rw [← Polynomial.aeval_map_algebraMap F,hq,minpoly.aeval]

omit [DecidableEq I] in
private theorem clear_weights (r : I → ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a : I → ℤ, ∀ i, (a i : ℚ) = n * r i := by
  let n := ∏ i, (r i).den
  have h (i : I) : ∃ a : ℤ, (a : ℚ) = n * r i := by
    obtain ⟨k,hk⟩ : (r i).den ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨k * (r i).num,?_⟩
    rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm ((r i).den : ℚ),
      mul_assoc,Rat.den_mul_eq_num]
  choose a ha using h
  exact ⟨n,Finset.prod_ne_zero_iff.mpr fun i _ => Rat.den_ne_zero _,a,ha⟩

omit [CharZero K] in
private theorem base_of_power {x : L} (h0 : x ≠ 0) (ho : x ∈ D.O) {n : ℕ} (hn : n ≠ 0)
    {u : Lˣ} (hu : u ∈ D.G) (hp : x^n/(u:L) ∈ range (algebraMap K L)) : x ∈ D.B := by
  obtain ⟨c,hc⟩ := hp
  obtain ⟨w,hw,eq⟩ := D.divisible _ hu n hn
  have he : x/(w:L) ∈ D.O := by
    rw [div_eq_mul_inv]
    exact D.O.mul_mem ho (by simpa using D.units _ (D.G.inv_mem hw))
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have h (v : V) : 0 ≤ D.w v (x/(w:L)) := by
    have val := D.w_const v c
    rw [hc,D.w_div _ (pow_ne_zero _ h0) u.ne_zero,D.w_pow,← eq v,
      ← mul_sub] at val
    rw [D.w_div _ h0 w.ne_zero,(mul_eq_zero.mp val).resolve_left hn']
  obtain ⟨b,hb⟩ := D.small _ he h
  rw [← div_mul_cancel₀ x w.ne_zero,← hb]
  exact D.B.mul_mem (D.B.algebraMap_mem _) (D.unit_mem hw)

theorem joint_descent (hg : ∀ i, g i ∈ D.G) (hi : LinearIndependent ℚ (D.vec ∘ g))
    (hδ : ∀ i j, δ i (g j : L) = if j = i then (g j : L) else 0)
    {x : L} (hx : IsAlgebraic (IntermediateField.adjoin K (range fun i => (g i : L))) x)
    (ho : x ∈ D.O) (hz : ∀ i, ∃ r : ℚ, δ i x = (r:K) • x) : x ∈ D.B := by
  by_cases h0 : x = 0
  · rw [h0]
    exact D.B.zero_mem
  let F := IntermediateField.adjoin K (range fun i => (g i : L))
  choose r hr using hz
  obtain ⟨n,hn,a,ha⟩ := clear_weights r
  let u := ∏ i, (g i)^a i
  have hu : u ∈ D.G := D.G.prod_mem fun i _ => D.G.zpow_mem (hg i) _
  have huF : (u:L) ∈ F := by
    rw [← laurentMon_unit g a]
    exact F.prod_mem fun i _ => F.toSubfield.zpow_mem
      (IntermediateField.subset_adjoin K _ ⟨i,rfl⟩) _
  have huO : x^n/(u:L) ∈ D.O := by
    rw [div_eq_mul_inv]
    exact D.O.mul_mem (D.O.pow_mem ho _) (by simpa using D.units _ (D.G.inv_mem hu))
  have halg : IsAlgebraic F (x^n/(u:L)) := by
    rw [div_eq_mul_inv]
    exact (hx.pow n).mul (isAlgebraic_algebraMap (⟨u,huF⟩ : F)).inv
  refine D.base_of_power h0 ho hn hu (D.algebraic_constant hg hi hδ halg huO ?_)
  intro i
  have he : (a i : K) = n * (r i : K) := by
    simpa using congrArg (fun x : ℚ => (x:K)) (ha i)
  have du : δ i (u : L) = (a i : K) • (u:L) := by
    rw [← laurentMon_unit g a]
    exact euler_monomial hδ i a
  have dx : δ i (x^n) = (a i : K) • (x^n) := by
    rw [Derivation.leibniz_pow,hr,he,nsmul_eq_mul,smul_eq_mul,Algebra.smul_def,
      Algebra.smul_def,map_mul,map_natCast]
    conv_rhs => arg 2; rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hn) |> congrArg (fun k => x^k)]
    rw [pow_succ]
    ring
  simp only [Derivation.leibniz_div,du,dx,smul_eq_mul,Algebra.smul_def]
  ring

end Data
end Crossings.Gap

