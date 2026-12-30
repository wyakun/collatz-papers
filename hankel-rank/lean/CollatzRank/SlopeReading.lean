module

public import CollatzRank.SlopeFilter
public import CollatzRank.DeterminantBound

/-! The second determinant reading. Each row is normalized at its own observation
time. Large gaps disappear before the estimate is applied. -/

@[expose] public section
namespace CollatzRank
open Matrix
noncomputable section

variable {X : ℕ → ℤ} {t u : ℕ → ℕ} {b N r m : ℕ}

theorem Observations.slope_bound (obs : Observations X t u b N)
    {i j : ℕ} (hi : i+j ≤ N) (hj : j ≤ r) :
    |slopeQ t u i (i+j)| ≤ 2^(b*r) := by
  have ht := obs.gap i (i+j) (by omega) hi
  have hu := (obs.odds i (i+j) (by omega) hi).2
  rw [Nat.add_sub_cancel_left] at ht hu
  rw [abs_of_pos (slopeQ_pos _ _ _ _)]
  calc
    _ ≤ (3:ℚ)^(b*j)/2^(b*j) :=
      div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hu) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    _ = (3/2:ℚ)^(b*j) := (div_pow _ _ _).symm
    _ ≤ 2^(b*r) := (pow_le_pow_left₀ (by norm_num) (by norm_num : (3/2:ℚ) ≤ 2) _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hj))

theorem slope_integral_any {i j M : ℕ} (h : t j ≤ M) :
    IntegralQ (2^M * slopeQ t u i j) := by
  let e := u j-u i
  let d := t j-t i
  have hd : d ≤ M := (Nat.sub_le _ _).trans h
  refine ⟨2^(M-d)*3^e,?_⟩
  push_cast
  change (2:ℚ)^(M-d)*3^e = 2^M*(3^e/2^d)
  rw [← mul_div_assoc, eq_div_iff (by positivity),
    mul_right_comm, ← pow_add, Nat.sub_add_cancel hd]

theorem slope_det_bounds (obs : Observations X t u b N) {a L ν R : ℕ} {A : ℕ → ℚ}
    (hA : ∀ j ≤ L, A j = slopeQ t u a (a+j)) (ha : a+L ≤ N)
    (hi : ν+R+2*m ≤ L+2) (hm : m ≤ r) (hR : m-1 ≤ R) :
    let z := fun i => A (ν+i)
    ∃ (T M U : ℕ) (B : ℚ),
      IntegralQ (2^T * (squareAt z m 0).det) ∧
      (squareAt z m R).det = 3^U/2^M*B ∧ DyadicQ B ∧
      |B| ≤ ((2:ℚ)^(2*(b*r)))^m ∧ T+m*(b*(R-(m-1))) ≤ M := by
  intro z
  let t₀ (i : Fin m) := a+(ν+i.val+(m-1))
  let t₁ (i : Fin m) := a+(ν+(R+i.val))
  let T (i : Fin m) := t (t₀ i)-t a
  let M (i : Fin m) := t (t₁ i)-t a
  let U (i : Fin m) := u (t₁ i)-u a
  let D : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => slopeQ t u (t₁ i) (t₁ i+j.val)
  have hlast (i j : Fin m) : t₁ i + j.val ≤ a+L := by dsimp [t₁]; omega
  have hnext (i : Fin m) : t₁ i ≤ N := le_trans (by dsimp [t₁]; omega) ha
  refine ⟨∑ i, T i, ∑ i, M i, ∑ i, U i, D.det, ?_, ?_, ?_, ?_, ?_⟩
  · apply det_scaled_rows
    intro i j
    rw [squareAt_apply]
    change IntegralQ (2^(T i)*A (ν+(0+(i.val+j.val))))
    rw [hA _ (by omega)]
    exact slope_clear obs (i := a) (k := ν+i.val+(m-1)) (by omega) (by omega)
  · have hmat : squareAt z m R =
        Matrix.of (fun i j => (3^U i/2^M i:ℚ)*D i j) := by
      ext i j
      rw [squareAt_apply, Matrix.of_apply]
      change A (ν+(R+(i.val+j.val))) = slopeQ t u a (t₁ i) * slopeQ t u (t₁ i) (t₁ i+j.val)
      rw [hA _ (by omega), show a+(ν+(R+(i.val+j.val))) = t₁ i+j.val by dsimp [t₁]; omega]
      have h₀ : a ≤ t₁ i := by dsimp [t₁]; omega
      have h₁ : t₁ i ≤ t₁ i+j.val := by omega
      have h₂ := (hlast i j).trans ha
      exact (slopeQ_mul (obs.clock h₀ (hnext i)) (obs.clock h₁ h₂)
        (obs.odds _ _ h₀ (hnext i)).1 (obs.odds _ _ h₁ h₂).1).symm
    rw [hmat, det_mul_column, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  · apply det_dyadic (t (a+L))
    intro i j
    exact slope_integral_any (u := u) (i := t₁ i) (obs.clock (hlast i j) ha)
  · have hmr : m ≤ b*r := hm.trans (by simpa using Nat.mul_le_mul_right r obs.stride)
    have hd := det_box hmr (A := D) (K := 2^(b*r)) (by positivity)
      (fun i j => obs.slope_bound ((hlast i j).trans ha) (by omega : j.val ≤ r))
    rwa [← pow_add, ← two_mul] at hd
  · have hshift (i : Fin m) : T i + b*(R-(m-1)) ≤ M i := by
      have h₁ : a ≤ t₀ i := by dsimp [t₀]; omega
      have h₂ : t₀ i ≤ t₁ i := by dsimp [t₀,t₁]; omega
      have h₃ := obs.clock h₁ (h₂.trans (hnext i))
      have hg := obs.gap _ _ h₂ (hnext i)
      rw [show t₁ i-t₀ i = R-(m-1) by dsimp [t₀,t₁]; omega] at hg
      dsimp [T,M]
      omega
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hshift i)

end
end CollatzRank
