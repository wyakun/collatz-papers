module

public import CollatzRank.AllOdd
public import CollatzRank.OddClock
public import CollatzRank.FirstReturn

/-! Sharp classification of rank one. A string of divisions by two may
end at any positive integer, even if its entire finite kernel is known. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {N : ℕ} {x : ℤ}

theorem state_rank_pos (hx : 0 < x) (N : ℕ) : 0 < stateRank x N := by
  by_contra! h
  obtain ⟨P,y,_,hp,hk,he⟩ := rank_extension _ (Nat.zero_le _) h
  have h₀ : y 0 ≠ 0 := by
    rw [he 0 (by omega),orbit]
    exact_mod_cast hx.ne'
  have := hp.positive_degree h₀
  rw [ratPoly_degree] at this
  omega

private theorem rank_one_cross (hx : 0 < x) (hN : 2 ≤ N) (hr : stateRank x N = 1) :
    ∀ i < N, x*orbit x (i+1) = orbit x 1*orbit x i := by
  obtain ⟨Q,hQ,hd,he⟩ := (rank_iff_relation (u := fun i => (orbit x i:ℚ))
    (L := N+1) (d := 1) (by omega)).mp hr.le
  have h (i : ℕ) (hi : i < N) :
      Q.coeff 0 * (orbit x i:ℚ) + Q.coeff 1 * (orbit x (i+1):ℚ) = 0 := by
    have hh := he i (by omega)
    rw [act_range _ _ _ (show Q.natDegree < 2 by omega)] at hh
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero] using hh
  have h₀ := h 0 (by omega)
  rw [orbit,Nat.zero_add] at h₀
  have h₁ : Q.coeff 1 ≠ 0 := by
    intro h₁
    rw [h₁,zero_mul,add_zero] at h₀
    have hz := (mul_eq_zero.mp h₀).resolve_right (by exact_mod_cast hx.ne')
    apply leadingCoeff_ne_zero.mpr hQ
    change Q.coeff Q.natDegree = 0
    rcases (show Q.natDegree = 0 ∨ Q.natDegree = 1 by omega) with ha|ha
    · rwa [ha]
    · rwa [ha]
  intro i hi
  have hh : (x:ℚ)*orbit x (i+1) = (orbit x 1:ℚ)*orbit x i := by
    apply mul_left_cancel₀ h₁
    linear_combination (x:ℚ)*h i hi - (orbit x i:ℚ)*h₀
  exact_mod_cast hh

private theorem first_even (hx : 0 < x) (h : x * orbit x 2 = orbit x 1 * orbit x 1) :
    2*orbit x 1 = x := by
  by_cases he : x%2 = 0
  · change 2*orbit x (0+1) = x
    rw [orbit,orbit,ite_eq_left he]
    omega
  have ho : 2*orbit x 1 = 3*x+1 := by
    change 2*orbit x (0+1) = _
    rw [orbit,orbit,ite_eq_right he]
    omega
  have hp := orbit_pos hx 1
  have hu : 2*orbit x 2 = orbit x 1 ∨ 2*orbit x 2 = 3*orbit x 1+1 := by
    change 2*orbit x (1+1) = _ ∨ 2*orbit x (1+1) = _
    rw [orbit]
    split <;> omega
  rcases hu with hh|hh
  · have hv : x = 2*orbit x 1 := by
      apply mul_right_cancel₀ hp.ne'
      linear_combination 2*h - x*hh
    exact hv.symm
  · have hv : x = orbit x 1 := by
      linear_combination 2*h - x*hh + orbit x 1*ho
    omega

theorem division_prefix (hd : (2:ℤ)^N ∣ x) {i : ℕ} (hi : i ≤ N) :
    x = 2^i * orbit x i := by
  obtain ⟨y,hy⟩ := (pow_dvd_pow (2:ℤ) hi).trans hd
  have hh := (strip_twos x (t := 0) (k := i) (y := y) hy).1
  rw [Nat.zero_add] at hh
  rwa [hh]

theorem rank_one_iff (hx : 0 < x) (hN : 2 ≤ N) :
    stateRank x N = 1 ↔ (2:ℤ)^N ∣ x := by
  constructor
  · intro hr
    have hc := rank_one_cross hx hN hr
    have h₁ := first_even hx (hc 1 (by omega))
    have hs (i : ℕ) (hi : i < N) : 2 * orbit x (i+1) = orbit x i := by
      apply mul_left_cancel₀ hx.ne'
      linear_combination 2*hc i hi + orbit x i*h₁
    refine ⟨orbit x N,?_⟩
    suffices ∀ i ≤ N, x = 2^i*orbit x i from this _ le_rfl
    intro i hi
    induction i with
    | zero => simp [orbit]
    | succ i ih => rw [pow_succ,mul_assoc,hs _ hi,← ih (by omega)]
  · intro hd
    refine Nat.le_antisymm ?_ (state_rank_pos hx N)
    let v (j : Fin 2) : ℚ := if j.val = 0 then -1 else 2
    apply recurrence_central (v := v) (by
      intro h
      have := congrFun h ⟨0,by decide⟩
      norm_num [v] at this)
    intro i hi
    have h : orbit x i = 2 * orbit x (i+1) := by
      apply mul_left_cancel₀ (pow_ne_zero i (by decide : (2:ℤ) ≠ 0))
      rw [← division_prefix hd (by omega : i ≤ N),← mul_assoc,← pow_succ,
        ← division_prefix hd (by omega : i+1 ≤ N)]
    change ∑ j : Fin 2, (orbit x (i+j.val):ℚ) * v j = 0
    norm_num [Fin.sum_univ_succ,v,h]
    ring

theorem dyadic_first_return (hN : 2 ≤ N) : FirstReturn ((2:ℤ)^N) (N-1) 2 := by
  have hp : 0 < (2:ℤ)^N := by positivity
  have hv (j : ℕ) (hj : j ≤ N) : orbit (2^N) (N-j) = 2^j := by
    have he : orbit (2^N) 0 = 2^(N-j)*(2:ℤ)^j := by rw [orbit,← pow_add,Nat.sub_add_cancel hj]
    simpa using (strip_twos _ he).1
  have h₁ := hv 1 (by omega)
  have h₂ := hv 2 hN
  have hz := hv 0 (Nat.zero_le _)
  rw [Nat.sub_zero,pow_zero] at hz
  have h : PeriodFrom ((2:ℤ)^N) (N-1) 2 := by
    apply return_period
    rw [show N-1+2 = N+1 by omega,orbit,hz,h₁]
    decide
  obtain ⟨a,p,hf⟩ := FirstReturn.of_periodic ⟨N-1,2,by decide,h⟩
  obtain ⟨ha,hd⟩ := hf.least _ _ (by decide) h
  have hp₀ := hf.pos
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hn : p ≠ 1 := fun he => not_fixed hp a (he ▸ hf.period)
  have he : p = 2 := by omega
  subst p
  have he : a = N-1 := by
    by_contra hne
    have h₃ := hf.period (N-2-a)
    rw [show a+2+(N-2-a) = N by omega,show a+(N-2-a) = N-2 by omega,hz,h₂] at h₃
    norm_num at h₃
  rwa [he] at hf

theorem arbitrarily_late_at_rank_one (B : ℕ) :
    ∃ (x : ℤ) (N a p : ℕ), 0 < x ∧ B ≤ N ∧ stateRank x N = 1 ∧
      FirstReturn x a p ∧ a+p = N+1 := by
  let N := B+2
  have hx : 0 < (2:ℤ)^N := by positivity
  have hN : 2 ≤ N := by dsimp [N]; omega
  exact ⟨2^N,N,N-1,2,hx,by dsimp [N]; omega,(rank_one_iff hx hN).mpr dvd_rfl,
    dyadic_first_return hN,by omega⟩

theorem all_odd_rank (hN : 2 ≤ N) : stateRank (2^N-1) N = 2 := by
  obtain ⟨hx,_,hr,_⟩ := all_odd_example N (by omega)
  have h₀ := state_rank_pos hx N
  have h₁ : stateRank (2^N-1) N ≠ 1 := by
    intro h
    have hh := Int.le_of_dvd hx ((rank_one_iff hx hN).mp h)
    omega
  omega

theorem all_odd_exact (hN : 0 < N) : stateRank (2^N-1) N = min N 2 := by
  by_cases hn : 2 ≤ N
  · rw [min_eq_right hn,all_odd_rank hn]
  have he : N = 1 := by omega
  subst N
  refine le_antisymm ?_ (state_rank_pos (by decide) 1)
  exact Matrix.rank_le_width (hankel (fun i => (orbit (2^1-1) i:ℚ)) 2 1)

end
end CollatzRank
