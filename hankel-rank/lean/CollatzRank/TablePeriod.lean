module

public import CollatzRank.FirstMismatch

/-! Recovery of the weighted table, including the bound on the sum of preperiod and period. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

def PeriodFrom (x : ℤ) (s p : ℕ) : Prop :=
  ∀ j, orbit x (s+p+j) = orbit x (s+j)

def OrbitPeriodic (x : ℤ) : Prop := ∃ s p, 0 < p ∧ PeriodFrom x s p

theorem return_period {x : ℤ} {s p : ℕ} (h : orbit x (s+p) = orbit x s) :
    PeriodFrom x s p := by
  intro j
  rw [orbit_add,h,← orbit_add]

theorem parity_unique {x : ℤ} {s t : ℕ}
    (he : ∀ j, orbit x (s+j) % 2 = 0 ↔ orbit x (t+j) % 2 = 0) :
    orbit x s = orbit x t := by
  have hd (n j : ℕ) : 2^n ∣ (orbit x (s+j)-orbit x (t+j)) := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      have hh := ih (j+1)
      rw [← Nat.add_assoc,← Nat.add_assoc t,orbit,orbit] at hh
      have h₁ := mul_dvd_mul_left (2:ℤ) hh
      rw [pow_succ']
      by_cases hz : orbit x (s+j) % 2 = 0
      · rw [ite_eq_left hz,ite_eq_left ((he j).mp hz)] at h₁
        rwa [show 2*(orbit x (s+j)/2-orbit x (t+j)/2) =
            orbit x (s+j)-orbit x (t+j) by have := (he j).mp hz; omega] at h₁
      · have hz' := (he j).not.mp hz
        rw [ite_eq_right hz,ite_eq_right hz',
          show 2*((3*orbit x (s+j)+1)/2-(3*orbit x (t+j)+1)/2) =
              3*(orbit x (s+j)-orbit x (t+j)) by omega,← pow_succ'] at h₁
        rw [← pow_succ']
        exact (neighbor_coprime 2).pow_left.dvd_of_dvd_mul_left h₁
  let z := orbit x s-orbit x t
  have h : (2:ℤ)^z.natAbs ∣ z := hd _ 0
  have hn := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow] at hn
  have hh : 2^z.natAbs ∣ z.natAbs := hn
  have hz : z.natAbs = 0 := by
    by_contra h'
    exact (not_le.mpr Nat.lt_two_pow_self) (Nat.le_of_dvd (by omega) hh)
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)

theorem table_zero_iff (x : ℤ) (o : Bool) (i : ℕ) :
    (table x o i:ℚ) = 0 ↔ (orbit x i % 2 = 0 ↔ o = true) := by
  have h := (scale3_pos x i).ne'
  cases o <;> by_cases hz : orbit x i % 2 = 0 <;> simp [table,hz,h]

/-- Global recovery and a return, with the multiplier recorded. -/
theorem table_certificate {x : ℤ} (o : Bool) {d N : ℕ} (hx : 0 < x)
    (hr : tableRank x o N ≤ d) (hN : quadLength d ≤ N)
    (hs : (x+1)*5^d < 2^(N-d)) :
    ∃ P : ℚ[X], LeastFilter (fun i => (table x o i:ℚ)) P ∧ P.natDegree ≤ d ∧
      ∃ s p j : ℕ, 0 < p ∧ s+p ≤ 2^d ∧
        P ∣ X^s*(X^p-C (3^j)) ∧ PeriodFrom x s p := by
  have hd : d < N := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h,pow_zero] at hs
    have he : (1:ℤ) ≤ 5^d := one_le_pow₀ (by decide)
    nlinarith
  obtain ⟨P,b,hP,hb,hk,he,hf⟩ := table_formal hr hN hd
  obtain ⟨s,p,j,hp,hsp,hj,hg⟩ := hf.tails hb.nonzero hb.kills
  rw [ratPoly_degree] at hsp
  have hdiv : P ∣ X^s*(X^p-C (3^j)) := by
    apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P _ hP).mpr
    apply hb.divides
    have he₃ : C (3:ℚ) = (3:ℚ[X]) := by
      simpa only [Nat.cast_ofNat] using map_natCast (C : ℚ →+* ℚ[X]) 3
    simpa [ratPoly,he₃] using hg
  have hsize : |intFilter P (lifted x o) 0| < 2^(N-d) := by
    have h₁ : |(3:ℤ)^j| ≤ 3^p := by
      rw [abs_of_pos (by positivity)]; exact pow_le_pow_right₀ (by decide) hj
    have h₂ := power_divisor_bound hp hdiv h₁ (by decide) (by omega : 0 ≤ x+1)
      (by decide : (0:ℤ) ≤ 2) (u := lifted x o) (fun i _ =>
        (lifted_abs o hx i).trans_eq (mul_comm _ _))
    exact lt_of_le_of_lt (h₂.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide) hk) (by omega))) hs
  have hh := table_match_all hb.kills hf he (divisor_unit hp hdiv) hsize
  have heq : b = fun i => (table x o i:ℚ) := funext hh
  refine ⟨ratPoly P,heq ▸ hb,by simpa using hk,s,p,j,hp,
    hsp.trans (Nat.pow_le_pow_right (by decide) hk),hb.divides _ hg,
    return_period (parity_unique ?_)⟩
  intro i
  have hw := congrFun hg i
  rw [act_period,Pi.zero_apply,sub_eq_zero,hh,hh] at hw
  have hz : (table x o (s+p+i):ℚ) = 0 ↔ (table x o (s+i):ℚ) = 0 := by
    rw [hw,mul_eq_zero]
    simp
  rw [table_zero_iff,table_zero_iff] at hz
  tauto

theorem weighted_period {x : ℤ} (o : Bool) {d N : ℕ} (hx : 0 < x)
    (hr : tableRank x o N ≤ d) (hN : quadLength d ≤ N)
    (hs : (x+1)*5^d < 2^(N-d)) :
    ∃ s p : ℕ, 0 < p ∧ s+p ≤ 2^d ∧ PeriodFrom x s p := by
  obtain ⟨_,_,_,s,p,_,hp,hsp,_,he⟩ := table_certificate o hx hr hN hs
  exact ⟨s,p,hp,hsp,he⟩

end
end CollatzRank
