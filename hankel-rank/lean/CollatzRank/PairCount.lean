module

public import CollatzRank.PairSupport

/-! Count ordered pairs of large prime powers. Their cost is shared across
the cyclotomic indices but the multiplicative totient pays for each pair. -/

@[expose] public section
namespace CollatzRank
open Finset
noncomputable section

def heavy (p t : ℕ) : Finset ℕ :=
  p.primeFactors.filter fun u => t < (primePart p u).totient

def carried (p t i : ℕ) : Finset ℕ :=
  (heavy p t).filter fun u => primePart p u ∣ i

variable {p t i m : ℕ} {D : Finset ℕ}

theorem primePart_totient (hi : 0 < i) :
    (∏ u ∈ i.primeFactors, (primePart i u).totient) = i.totient := by
  rw [Nat.totient_eq_prod_factorization hi.ne']
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  refine prod_congr rfl fun u hu => ?_
  have h := Nat.prime_of_mem_primeFactors hu
  exact Nat.totient_prime_pow h (h.factorization_pos_of_dvd hi.ne' (Nat.dvd_of_mem_primeFactors hu))

theorem carried_cost (hi : 0 < i) (p t : ℕ) : (t+1)^(carried p t i).card ≤ i.totient := by
  have hc (u : ℕ) (hu : u ∈ carried p t i) :
      u ∈ i.primeFactors ∧ t+1 ≤ (primePart i u).totient := by
    obtain ⟨ho,hd⟩ := mem_filter.mp hu
    obtain ⟨hp,ht⟩ := mem_filter.mp ho
    obtain ⟨hpr,hdv,hn⟩ := Nat.mem_primeFactors.mp hp
    have hf := hpr.factorization_pos_of_dvd hn hdv
    have hu' : u ∈ i.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpr,(dvd_pow_self u hf.ne').trans hd,hi.ne'⟩
    have hw : primePart p u ∣ primePart i u :=
      pow_dvd_pow _ ((hpr.pow_dvd_iff_le_factorization hi.ne').mp hd)
    exact ⟨hu',ht.trans_le (Nat.le_of_dvd
      (Nat.totient_pos.mpr (primePart_pos hu')) (Nat.totient_dvd_of_dvd hw))⟩
  calc
    _ = ∏ _ ∈ carried p t i, (t+1) := by simp
    _ ≤ ∏ u ∈ carried p t i, (primePart i u).totient :=
      prod_le_prod (fun u hu => (hc u hu).2)
    _ ≤ ∏ u ∈ i.primeFactors, (primePart i u).totient :=
      prod_le_prod_of_subset_of_one_le (fun u hu => (hc u hu).1)
        (fun _ hu _ => Nat.totient_pos.mpr (primePart_pos hu))
    _ = _ := primePart_totient hi

private theorem pairs_power (ht : 2 ≤ t) (k : ℕ) :
    (k*k-k)*(t+1)^2 ≤ 2*(t+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : k ≤ 1
    · interval_cases k <;> norm_num
    have hk : (k+1)*(k+1)-(k+1) ≤ (k*k-k)*3 := by
      have he : k*k-k+k = k*k := Nat.sub_add_cancel (Nat.le_mul_self _)
      have he' : (k+1)*(k+1)-(k+1)+(k+1) = (k+1)*(k+1) :=
        Nat.sub_add_cancel (Nat.le_mul_self _)
      nlinarith
    calc
      _ ≤ ((k*k-k)*3)*(t+1)^2 := Nat.mul_le_mul_right _ hk
      _ = ((k*k-k)*(t+1)^2)*3 := by ring
      _ ≤ 2*(t+1)^k*(t+1) := Nat.mul_le_mul ih (by omega)
      _ = _ := by rw [pow_succ,mul_assoc]

theorem PairSupport.count (h : PairSupport D p) (ho : Orders D m) (ht : 2 ≤ t) :
    let c := (heavy p t).card
    (c*c-c)*(t+1)^2 ≤ 2*m := by
  have hsub : (heavy p t).offDiag ⊆ D.biUnion (fun i => (carried p t i).offDiag) := by
    rintro ⟨u,v⟩ hmem
    obtain ⟨hu,hv,hn⟩ := mem_offDiag.mp hmem
    obtain ⟨i,hi,hiu,hiv⟩ := h u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
    exact mem_biUnion.mpr ⟨i,hi,mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨hu,hiu⟩,mem_filter.mpr ⟨hv,hiv⟩,hn⟩⟩
  dsimp only
  rw [← offDiag_card]
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  have he : (∑ i ∈ D, 2*i.totient) ≤ 2*m := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ ho.2
  refine (sum_le_sum (fun i hi => ?_)).trans he
  rw [offDiag_card]
  exact (pairs_power ht _).trans (Nat.mul_le_mul_left _ (carried_cost (ho.1 i hi) p t))

theorem PairSupport.state_bound (h : PairSupport D p) (hp : 0 < p)
    (ho : Orders D m) (t : ℕ) :
    p ≤ Nat.lcmUpto (2*t) * (2*m)^(heavy p t).card := by
  let V := (∏ u ∈ heavy p t, primePart p u)
  have hv : 0 < V := prod_pos fun u hu => primePart_pos (mem_filter.mp hu).1
  have hn := Nat.mul_pos (Nat.lcmUpto_pos (2*t)) hv
  have hd : p ∣ Nat.lcmUpto (2*t) * V := by
    rw [← Nat.factorization_prime_le_iff_dvd hp.ne' hn.ne']
    intro u hu
    by_cases ha : u ∣ p
    · have hu' := Nat.mem_primeFactors.mpr ⟨hu,ha,hp.ne'⟩
      rw [← hu.pow_dvd_iff_le_factorization hn.ne']
      by_cases he : t < (primePart p u).totient
      · exact dvd_mul_of_dvd_right
          (dvd_prod_of_mem (primePart p) (mem_filter.mpr ⟨hu',he⟩)) _
      · exact dvd_mul_of_dvd_left (dvd_lcmUpto_totient (primePart_pos hu') (le_of_not_gt he)) _
    · rw [Nat.factorization_eq_zero_of_not_dvd ha]
      exact Nat.zero_le _
  exact (Nat.le_of_dvd hn hd).trans (Nat.mul_le_mul_left _
    (prod_le_pow_card _ _ _ (fun _ hu => h.part_bound ho (mem_filter.mp hu).1)))

theorem PairSupport.cutoff (h : PairSupport D p) (ho : Orders D m) (ht : 2 ≤ t) :
    ((heavy p t).card-1)*(t+1) ≤ Nat.sqrt (2*m) := by
  let c := (heavy p t).card
  have he : (c-1)*(c-1) ≤ c*c-c := by
    rw [← Nat.mul_sub_one]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [Nat.le_sqrt]
  change (c-1)*(t+1)*((c-1)*(t+1)) ≤ _
  rw [show (c-1)*(t+1)*((c-1)*(t+1)) = (c-1)*(c-1)*(t+1)^2 by ring]
  exact (Nat.mul_le_mul_right _ he).trans (h.count ho ht)

end
end CollatzRank
