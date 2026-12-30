module

public import CollatzRank.SlopeFilter
public import CollatzRank.DeterminantBound

/-! Reading a determinant at the original integer seed, retaining integrality at
the second endpoint. Coefficient and size estimates use powers of two. -/

@[expose] public section
namespace CollatzRank
open Polynomial Matrix
noncomputable section

variable {X : ℕ → ℤ} {t u : ℕ → ℕ} {b N r : ℕ}

theorem act_integral {G : ℤ[X]} {y : ℕ → ℚ} {i : ℕ}
    (he : ∀ j ≤ G.natDegree, y (i+j) = (X (i+j):ℚ)) :
    IntegralQ (act (ratPoly G) y i) := by
  rw [act_int_range]
  refine ⟨∑ j ∈ Finset.range (G.natDegree+1), G.coeff j * X (i+j),?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), Int.cast_mul]

theorem origin_det_integral {G : ℤ[X]} {y : ℕ → ℚ} {m R L : ℕ}
    (he : ∀ j ≤ L, y j = (X j:ℚ)) (hi : R+2*m+G.natDegree ≤ L+2) :
    IntegralQ (squareAt (act (ratPoly G) y) m R).det := by
  apply det_integral
  intro i j
  rw [squareAt_apply]
  exact act_integral (X := X) (fun a ha => he _ (by omega))

theorem origin_det_bound (obs : Observations X t u b N)
    {G : ℤ[X]} {y : ℕ → ℚ} {m L : ℕ} (hl : L ≤ N)
    (he : ∀ j ≤ L, y j = (X j:ℚ)) (hi : 2*m+G.natDegree ≤ L+2)
    (hr : m+G.natDegree ≤ r)
    (hc : coeffSize G ≤ (X 0+1)*2^(6*(b*r))) :
    |(squareAt (act (ratPoly G) y) m 0).det| ≤
     (((X 0:ℚ)+1)^2*2^(9*(b*r)))^m := by
  let D := b*r
  let U := (X 0:ℚ)+1
  have hu : 0 < U := by
    have hx : (0:ℚ) < X 0 := by exact_mod_cast obs.pos 0
    unfold U
    linarith
  have hd : m ≤ D := (show m ≤ r by omega).trans (by
    simpa [D] using Nat.mul_le_mul_right r obs.stride)
  have hbox (i j : Fin m) :
      |squareAt (act (ratPoly G) y) m 0 i j| ≤ U^2 * 2^(8*D) := by
    have hest (a : ℕ) (ha : a ≤ G.natDegree) :
        |y (0+(i.val+j.val)+a)| ≤ 2^(2*D)*U := by
      let l := 0+(i.val+j.val)+a
      have hl' : l ≤ L := by dsimp [l]; omega
      have hbr : b*l ≤ 2*D := by
        rw [show 2*D = b*(2*r) by dsimp [D]; ring]
        exact Nat.mul_le_mul_left _ (by dsimp [l]; omega)
      have hx : (0:ℚ) < X l := by exact_mod_cast obs.pos l
      have h₀ := obs.growth 0 l (Nat.zero_le _) (hl'.trans hl)
      rw [Nat.sub_zero] at h₀
      change |y l| ≤ _
      rw [he l hl', abs_of_pos hx]
      apply le_trans (show (X l:ℚ) ≤ (3/2:ℚ)^(b*l)*U by dsimp [U]; linarith)
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by norm_num) (by norm_num : (3/2:ℚ) ≤ 2) _).trans
          (pow_le_pow_right₀ (by norm_num) hbr)) hu.le
    rw [squareAt_apply]
    refine (act_int_bound G _ _ hest).trans ?_
    have hc' : (coeffSize G:ℚ) ≤ U*2^(6*D) := by unfold U D; exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (2:ℚ)^(2*D)*U)).trans_eq ?_
    rw [show 8*D = 6*D+2*D by omega, pow_add]
    ring
  refine (det_box hd (by positivity) hbox).trans_eq ?_
  change _ = (U^2*2^(9*D))^m
  rw [show 9*D = D+8*D by omega, pow_add]
  ring

end
end CollatzRank
