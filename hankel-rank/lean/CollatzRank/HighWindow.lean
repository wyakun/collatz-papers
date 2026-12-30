module

public import CollatzRank.SlopeReading
public import CollatzRank.OriginReading

/-! Combining the two readings gives a bound on the duration of a high interval.
The integer-parameter version trades precision in individual estimates for simple constants. -/

@[expose] public section
namespace CollatzRank
open Polynomial Matrix
noncomputable section

variable {X : ℕ → ℤ} {t u : ℕ → ℕ} {b N r m : ℕ}

/-- The common factor gives a power of two at both ends. Take an m-th root to
measure actual elapsed time instead of a sum over m rows. -/
theorem common_duration (obs : Observations X t u b N)
    {a L ν R : ℕ} {A y : ℕ → ℚ} {F G : ℤ[X]}
    (hA : ∀ j ≤ L, A j = slopeQ t u a (a+j)) (ha : a+L ≤ N)
    (hi : ν+R+2*m ≤ L+2) (hm : m ≤ r) (hR : m-1 ≤ R)
    (hf : (ratPoly F).natDegree = m) (hf₀ : (ratPoly F).coeff 0 ≠ 0)
    (hm₀ : 0 < m)
    (hz : LeastFilter (fun i => A (ν+i)) (ratPoly F))
    (hw : LeastFilter (act (ratPoly G) y) (ratPoly F))
    (he : ∀ j ≤ L, y j = (X j:ℚ)) (hwlen : R+2*m+G.natDegree ≤ L+2)
    (hgr : m+G.natDegree ≤ r)
    (hc : coeffSize G ≤ (X 0+1)*2^(6*(b*r))) :
    (2:ℚ)^(b*(R-(m-1))) ≤ ((X 0:ℚ)+1)^2*2^(11*(b*r)) := by
  obtain ⟨T,M,U,B,h₀,h₁,hB,hba,hg⟩ := slope_det_bounds obs hA ha hi hm hR
  let w := act (ratPoly G) y
  let z := fun i => A (ν+i)
  have htr : (squareAt w m R).det * (squareAt z m 0).det =
      (squareAt z m R).det * (squareAt w m 0).det := by
    rw [← hf]
    exact hankel_transport hw.isSolution hz.isSolution R
  have hm' : 0 < (ratPoly F).natDegree := hf.symm ▸ hm₀
  have hwR : (squareAt w m R).det ≠ 0 := by
    rw [← hf]; exact hw.det_ne hm' hf₀ R
  have hz₀ : (squareAt z m 0).det ≠ 0 := by
    rw [← hf]; exact hz.det_ne hm' hf₀ 0
  have hw₀ : IntegralQ (squareAt w m 0).det := origin_det_integral he (by omega)
  have hw₁ : IntegralQ (squareAt w m R).det := origin_det_integral he hwlen
  have ht := det_two_readings htr hw₀ hw₁ hwR hz₀ h₀ h₁ hB hg
  have hl : L ≤ N := by omega
  have hwabs : |(squareAt w m 0).det| ≤ (((X 0:ℚ)+1)^2*2^(9*(b*r)))^m :=
    origin_det_bound obs hl he (by omega) hgr hc
  have hmul := ht.trans (mul_le_mul hwabs hba (abs_nonneg _) (by positivity))
  rw [Nat.mul_comm m (b*(R-(m-1))), pow_mul, ← mul_pow, mul_assoc _ ((2:ℚ)^(9*(b*r))),
    ← pow_add, show 9*(b*r)+2*(b*r) = 11*(b*r) by omega] at hmul
  exact le_of_pow_le_pow_left₀ hm₀.ne' (by positivity) hmul

/-- A high interval ending at least r observations before the end cannot last long.
All factors and the high-interval extension are obtained inside this proof. -/
theorem high_window_duration (obs : Observations X t u b N)
    (hn : 3*r ≤ N) (hr : centralRank (fun i => (X i:ℚ)) (N+1) ≤ r)
    {a L : ℕ} (ha : a+L ≤ N-r) (hl : 2*r ≤ L)
    (hh : ∀ j, a ≤ j → j ≤ a+L → (X 0+1)*2^(9*(b*r)) < X j+1) :
    (2:ℚ)^(b*(L+1+r)) ≤ ((X 0:ℚ)+1)^2 * 2^(15*(b*r)) := by
  have hr₀ := (sample_rank_pos obs).trans_le hr
  obtain ⟨P,y,_,hp,_,hk,he,hsmall⟩ := source_filter obs hn hr
  obtain ⟨A,hact,hA⟩ := extend_slopes obs hp hr₀ hk (hsmall P (dvd_refl _)) he ha
    (by omega : r ≤ L) hh
  have hpos (i : ℕ) (hi : i ≤ P.natDegree) : A i ≠ 0 := by
    rw [hA _ (by omega)]; exact (slopeQ_pos _ _ _ _).ne'
  obtain ⟨ν,F,G,heq,hs,hf,hf₀,hz,hw⟩ := common_filters hp hact hpos
  have hP₀ : F*G ≠ 0 := heq ▸ ratPoly_ne.mp hp.nonzero
  have hdeg : P.natDegree = F.natDegree + G.natDegree := by
    rw [heq, natDegree_mul (left_ne_zero_of_mul hP₀) (right_ne_zero_of_mul hP₀)]
  let m := F.natDegree
  let R := L-P.natDegree-m+2
  have hlen : R+P.natDegree+m = L+2 := by dsimp [R,m]; omega
  have hfm : F.natDegree = m := rfl
  have hvg : G ∣ P := by rw [heq]; exact dvd_mul_left _ _
  have hu : 1 ≤ (X 0:ℚ)+1 := by
    have : (0:ℚ) < X 0 := by exact_mod_cast obs.pos 0
    linarith
  have hgap : (2:ℚ)^(b*(R-(m-1))) ≤ ((X 0:ℚ)+1)^2 * 2^(11*(b*r)) := by
    by_cases hrm : m-1 ≤ R
    · exact common_duration obs (ν := ν) (R := R) (m := m) hA
        (by omega) (by omega) (by omega) hrm (ratPoly_degree F)
        (by rw [ratPoly_coeff]; exact_mod_cast hf₀) hf hz hw
        (fun j hj => he j (by omega)) (by omega) (by omega) (hsmall _ hvg)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hrm), Nat.mul_zero, pow_zero]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ (by norm_num))
  have hlr : L+1+r ≤ R-(m-1)+4*r := by omega
  calc
    _ ≤ 2^(b*(R-(m-1)+4*r)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hlr)
    _ = (2:ℚ)^(b*(R-(m-1))) * 2^(4*(b*r)) := by
      rw [Nat.mul_add, pow_add, show b*(4*r) = 4*(b*r) by ring]
    _ ≤ ((X 0:ℚ)+1)^2 * 2^(11*(b*r))*2^(4*(b*r)) :=
      mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, show 11*(b*r)+4*(b*r) = 15*(b*r) by omega]

end
end CollatzRank
