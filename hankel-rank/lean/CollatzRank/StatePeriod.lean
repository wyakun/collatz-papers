module

public import CollatzRank.ReverseDivision

/-! The return bound for consecutive positive integer states. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

theorem residual_vanish {A B : ℤ[X]} {s p h : ℕ}
    {x : ℤ} {R k : ℕ} {y : ℕ → ℚ}
    (hx : 0 < x) (hp : 0 < p)
    (ha : A ∣ X^s*(X^p-C 1)) (hb : B ∣ X^p-C (3^h)) (hb' : B ≠ 0)
    (hdeg : A.natDegree+B.natDegree ≤ k)
    (hmatch : ∀ j < R+k, y j = orbit x j)
    (hsmall : (x+1)*3^(k-1) < 2^R)
    (hkill : act (ratPoly B) (timesTwo (act (ratPoly A) y)) = 0) :
    act (ratPoly A) y = 0 := by
  let v := act (ratPoly A) y
  let w := timesTwo v
  let z (i : ℕ) := 2^i*intFilter A (orbit x) i
  have he (i : ℕ) (hi : i < R+B.natDegree) : w i = z i := by
    dsimp [w,timesTwo,z,v]
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      intFilter_cast A (y := y) (fun j hj => hmatch _ (by omega))]
  have hrec (i : ℕ) (hi : i < R) : intFilter B z i = 0 := by
    have he' := intFilter_cast B (t := i) (u := z) (y := w)
      (fun j hj => he _ (by omega))
    have hz := he'.trans (congrFun hkill i)
    exact_mod_cast (show (intFilter B z i : ℚ) = 0 from hz)
  have hd := reverse_div (odd_at_zero hp hb) hrec
    (fun i => dvd_mul_right (2^i) (intFilter A (orbit x) i))
  have hw : w = 0 := by
    apply act_unique (ratPoly_ne.mpr hb') hkill
    rw [ratPoly_degree]
    intro i hi
    have hsize : |z i| < 2^R := by
      refine lt_of_le_of_lt ((affine_filtered_bound hx hp ha i).trans ?_) hsmall
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) (by omega)) (by omega)
    change w i = 0
    rw [he i (by omega),int_vanish (hd i) hsize,Int.cast_zero]
  funext i
  exact (mul_eq_zero.mp (show 2^i*v i = 0 from congrFun hw i)).resolve_left (by positivity)

/-- The division bound turns any period of the formal branch word into
a period of the formal values, starting at the same date. -/
theorem formal_repeat {P : ℤ[X]} {y : ℕ → ℚ} {x : ℤ} {N d : ℕ}
    (hx : 0 < x) (hy : LeastFilter y (ratPoly P)) (hk : P.natDegree ≤ d)
    (he : ∀ j ≤ N-d+P.natDegree, y j = orbit x j) (hf : FormalState y)
    (hs : (x+1)*3^(d-1) < 2^(N-d+1)) (t : ℕ) :
    ∃ s p, t ≤ s ∧ 0 < p ∧ s+p ≤ t+2^d ∧ y (s+p) = y s := by
  have h0 : 0 < y 0 := by rw [he 0 (by omega),orbit]; exact_mod_cast hx
  have hj := hy.positive_degree h0.ne'
  obtain ⟨s,p,hst,hp,hsp,hw⟩ := formal_pair hf h0 hy.nonzero hy.kills hj t
  rw [ratPoly_degree] at hsp
  refine ⟨s,p,hst,hp,hsp.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hk) _),?_⟩
  rcases hw with hh | hw
  · exact hh
  obtain ⟨h,_,ht⟩ := branches_filter hf hw
  obtain ⟨A,B,ha,hb,hdeg,hb',hv⟩ := state_filters hy ht
  rw [ratPoly_degree] at hdeg
  have hsmall : (x+1)*3^(P.natDegree-1) < 2^(N-d+1) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide) (Nat.sub_le_sub_right hk 1)) (by omega)) hs
  have ha' := residual_vanish hx hp ha hb hb' hdeg (fun j h => he j (by omega)) hsmall hv
  obtain ⟨F,hF⟩ := ha
  have hz : act (X^s*(X^p-C (1:ℚ))) y = 0 := by
    have hzero : act (ratPoly (X^s*(X^p-C 1))) y = 0 := by
      rw [hF,ratPoly_mul,mul_comm,act_mul,ha',map_zero]
    simpa [ratPoly] using hzero
  have he' := congrFun hz 0
  rwa [act_period,Nat.add_zero,Nat.add_zero,one_mul,Pi.zero_apply,sub_eq_zero] at he'

/-- One certificate covers both the entire state sequence and a short return. -/
theorem state_certificate {x : ℤ} {N d : ℕ} (hx : 0 < x)
    (hr : stateRank x N ≤ d) (hN : quadLength d ≤ N)
    (hs : (x+1)*3^(d-1) < 2^(N-d+1)) :
    ∃ P : ℚ[X], LeastFilter (fun i => (orbit x i:ℚ)) P ∧ P.natDegree ≤ d ∧
      ∃ s p : ℕ, 0 < p ∧ s+p ≤ 2^d ∧ PeriodFrom x s p := by
  obtain ⟨P,y,_,hy,hk,he,hf⟩ := state_formal hr hN
  have hpair := formal_repeat hx hy hk he hf hs
  have hreal := hf.real_of_returns (x := x) (he 0 (by omega)) (fun t => by
    obtain ⟨a,p,h₁,h₂,_,h₃⟩ := hpair t
    exact ⟨a,p,h₁,h₂,h₃⟩)
  obtain ⟨s,p,_,hp,hsp,heq⟩ := hpair 0
  rw [hreal] at hy heq
  change (orbit x (s+p):ℚ) = orbit x s at heq
  exact ⟨ratPoly P,hy,by simpa using hk,s,p,hp,by simpa using hsp,
    return_period (by exact_mod_cast heq)⟩

theorem state_period_bound {x : ℤ} {N d : ℕ} (hx : 0 < x)
    (hr : stateRank x N ≤ d) (hN : quadLength d ≤ N)
    (hs : (x+1)*3^(d-1) < 2^(N-d+1)) :
    ∃ s p : ℕ, 0 < p ∧ s+p ≤ 2^d ∧ PeriodFrom x s p := by
  obtain ⟨_,_,_,h⟩ := state_certificate hx hr hN hs
  exact h

theorem state_period {x : ℤ} {N d : ℕ} (hx : 0 < x)
    (hr : stateRank x N ≤ d) (hN : quadLength d ≤ N)
    (hs : (x+1)*3^(d-1) < 2^(N-d+1)) :
    OrbitPeriodic x := by
  obtain ⟨s,p,hp,_,h⟩ := state_period_bound hx hr hN hs
  exact ⟨s,p,hp,h⟩

end
end CollatzRank
