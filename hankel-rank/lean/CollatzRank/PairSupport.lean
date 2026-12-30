module

public import CollatzRank.Differences

/-! A least period forces every pair of its exact prime powers to occur
together in a cyclotomic index of the state recurrence. -/

@[expose] public section
namespace CollatzRank
open Finset Polynomial
noncomputable section

def primePart (p u : ℕ) := u ^ p.factorization u

def PairSupport (D : Finset ℕ) (p : ℕ) : Prop :=
  ∀ u ∈ p.primeFactors, ∀ v ∈ p.primeFactors,
    ∃ i ∈ D, primePart p u ∣ i ∧ primePart p v ∣ i

variable {p i u m : ℕ} {F : ℚ[X]} {D : Finset ℕ}

theorem part_dvd_or_drop (hp : 0 < p) (hu : u ∈ p.primeFactors) (hi : i ∣ p) :
    primePart p u ∣ i ∨ i ∣ p/u := by
  have hpr := Nat.prime_of_mem_primeFactors hu
  obtain ⟨r,hr⟩ := hi
  have hi₀ : i ≠ 0 := left_ne_zero_of_mul (hr ▸ hp.ne' : i*r ≠ 0)
  have hr₀ : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hp.ne' : i*r ≠ 0)
  by_cases hd : u ∣ r
  · right
    rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors hu),hr,mul_comm]
    exact mul_dvd_mul_left _ hd
  · left
    rw [primePart,hpr.pow_dvd_iff_le_factorization hi₀,hr,Nat.factorization_mul hi₀ hr₀,
        Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,add_zero]

theorem subset_binomial {j : ℕ} (hj : 0 < j) (hD : ∀ i ∈ D, i ∣ j) :
    (∏ i ∈ D, cyclotomic i ℚ) ∣ X^j - 1 := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hj ℚ]
  exact prod_dvd_prod_of_subset _ _ _ (fun i hi => Nat.mem_divisors.mpr ⟨hD i hi,hj.ne'⟩)

theorem pair_support (hp : 0 < p) (hn : F ≠ 0) (hd : F ∣ X^p-1)
    (hm : NoMixedPeriod F p) :
    ∃ D : Finset ℕ, Orders D F.natDegree ∧
      (∀ i, i ∈ D ↔ i ∣ p ∧ cyclotomic i ℚ ∣ F) ∧
      F ∣ (∏ i ∈ D, cyclotomic i ℚ) ∧ PairSupport D p := by
  obtain ⟨D,hD,hdiv,hdef,hF⟩ := cyclotomic_cover hp hn hd
  refine ⟨D,hD,hdef,hF,?_⟩
  intro u hu v hv
  have shrink (r : ℕ) (h : r ∈ p.primeFactors) : 0 < p/r ∧ p/r < p := by
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp h
    exact ⟨Nat.div_pos (Nat.le_of_dvd hp hd') hp'.pos,Nat.div_lt_self hp hp'.one_lt⟩
  obtain ⟨hu₀,hu₁⟩ := shrink u hu
  obtain ⟨hv₀,hv₁⟩ := shrink v hv
  by_contra! h
  apply hm _ _ hu₀ hu₁ hv₀ hv₁
  refine hF.trans ?_
  rw [← prod_filter_mul_prod_filter_not D (fun i => i ∣ p/u) (fun i => cyclotomic i ℚ)]
  refine mul_dvd_mul (subset_binomial hu₀ (fun _ hi => (mem_filter.mp hi).2))
    (subset_binomial hv₀ ?_)
  intro i hi
  obtain ⟨hi',hn'⟩ := mem_filter.mp hi
  have hiu := (part_dvd_or_drop hp hu (hdiv _ hi')).resolve_right hn'
  exact (part_dvd_or_drop hp hv (hdiv _ hi')).resolve_left (h i hi' hiu)

theorem primePart_pos (hu : u ∈ p.primeFactors) : 0 < primePart p u :=
  Nat.pow_pos (Nat.prime_of_mem_primeFactors hu).pos

theorem primePart_le (hu : u ∈ p.primeFactors) : primePart p u ≤ 2*(primePart p u).totient := by
  have hp := Nat.prime_of_mem_primeFactors hu
  have hn := (Nat.mem_primeFactors.mp hu).2.2
  have he := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hu)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [primePart,hj,Nat.totient_prime_pow_succ hp,pow_succ]
  rw [mul_left_comm 2 (u^j)]
  exact Nat.mul_le_mul_left _ (by have := hp.two_le; omega)

theorem PairSupport.part_bound (h : PairSupport D p) (ho : Orders D m)
    (hu : u ∈ p.primeFactors) : primePart p u ≤ 2*m := by
  obtain ⟨i,hi,hiu,_⟩ := h u hu u hu
  have he := Nat.le_of_dvd (Nat.totient_pos.mpr (ho.1 i hi)) (Nat.totient_dvd_of_dvd hiu)
  have hb : i.totient ≤ m := (single_le_sum (f := Nat.totient)
    (fun _ _ => Nat.zero_le _) hi).trans ho.2
  exact (primePart_le hu).trans (Nat.mul_le_mul_left 2 (he.trans hb))

end
end CollatzRank
