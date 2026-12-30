module

public import CollatzRank.SourceFilter

/-! The high-interval slope relation, including the denominator of a long even run. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

theorem act_int_range (P : ℤ[X]) (v : ℕ → ℚ) (i : ℕ) :
    act (ratPoly P) v i =
      ∑ j ∈ Finset.range (P.natDegree+1), (P.coeff j:ℚ) * v (i+j) := by
  rw [act_range (n := P.natDegree+1) _ _ _ (by simp)]
  simp only [ratPoly_coeff]

theorem act_int_bound (P : ℤ[X]) (v : ℕ → ℚ) (i : ℕ) {M : ℚ}
    (h : ∀ j ≤ P.natDegree, |v (i+j)| ≤ M) :
    |act (ratPoly P) v i| ≤ (coeffSize P:ℚ) * M := by
  rw [act_int_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [coeffSize, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [abs_mul, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (h _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (abs_nonneg _)

theorem slope_threshold {r b : ℕ} (hd : 0 < b*r)
    {X Y C D β α : ℚ} {e : ℕ} (he : e ≤ b*r) (hD : 0 < D)
    (hX : 0 ≤ X) (hC : 1 ≤ C)
    (hm : ∃ z : ℤ, (z:ℚ) = D*α)
    (hβ : |β| ≤ C * 2^(b*r)) (hh : α*X + β = 0)
    (hend : Y - (3^e/D)*X + 1 ≤ 2^(b*r))
    (hy : C*2^(3*(b*r)) < Y+1) : α = 0 := by
  by_contra hne
  obtain ⟨z,hz⟩ := hm
  have hz₀ : z ≠ 0 := by
    intro h
    exact (mul_ne_zero hD.ne' hne) (by rw [← hz,h]; simp)
  have hz₁ : 1 ≤ |(z:ℚ)| := by exact_mod_cast Int.one_le_abs hz₀
  have hα : 1 ≤ D*|α| := by rwa [hz, abs_mul, abs_of_pos hD] at hz₁
  have hαX : |α| * X = |β| := by
    rw [← abs_of_nonneg hX, ← abs_mul, show α*X = -β by linarith, abs_neg]
  have hbound : X ≤ D*(C*2^(b*r)) := by
    calc
      _ ≤ D*|α| * X := le_mul_of_one_le_left hX hα
      _ = D*|β| := by rw [mul_assoc,hαX]
      _ ≤ _ := mul_le_mul_of_nonneg_left hβ hD.le
  have hC₀ : 0 ≤ C := by linarith
  have h₁ : (3:ℚ)^e/D * X ≤ 3^(b*r)*(C*2^(b*r)) := by
    calc
      _ ≤ 3^e/D * (D*(C*2^(b*r))) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 3^e*(C*2^(b*r)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) (by positivity)
  have h₂ : (3:ℚ)^(b*r)+1 ≤ 4^(b*r) := by
    exact_mod_cast (show (3:ℕ)^(b*r)+1 ≤ 4^(b*r) from Nat.pow_lt_pow_left (by decide) hd.ne')
  have h₃ : (2:ℚ)^(b*r) ≤ C*2^(b*r) := le_mul_of_one_le_left (by positivity) hC
  apply (not_le_of_gt hy)
  calc
    _ ≤ (3^(b*r)+1)*(C*2^(b*r)) := by linarith
    _ ≤ 4^(b*r)*(C*2^(b*r)) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = C*2^(3*(b*r)) := by
      rw [pow_mul (2:ℚ) 3 (b*r), show (2:ℚ)^3 = 4*2 by norm_num, mul_pow]
      ring

variable {X : ℕ → ℤ} {t u : ℕ → ℕ} {b N r : ℕ}

theorem Observations.clock (obs : Observations X t u b N)
    {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) : t i ≤ t j :=
  (Nat.le_add_right _ _).trans (obs.gap i j h hj)

theorem slope_clear (obs : Observations X t u b N)
    {i k : ℕ} (hi : i+k ≤ N) {j : ℕ} (hj : j ≤ k) :
    ∃ z : ℤ, (z:ℚ) = (2:ℚ)^(t (i+k)-t i) * slopeQ t u i (i+j) := by
  have h₀ := obs.clock (show i+j ≤ i+k by omega) hi
  let e := u (i+j)-u i
  let s := t (i+k)-t i
  let d := t (i+j)-t i
  have hds : d ≤ s := by dsimp [d,s]; omega
  refine ⟨3^e * 2^(s-d),?_⟩
  push_cast
  change (3:ℚ)^e * 2^(s-d) = 2^s * (3^e/2^d)
  rw [← mul_div_assoc, eq_div_iff (by positivity), mul_assoc, ← pow_add,
    Nat.sub_add_cancel hds, mul_comm]

theorem slope_sum_clear (obs : Observations X t u b N)
    (P : ℤ[X]) {i : ℕ} (hi : i+P.natDegree ≤ N) :
    ∃ z : ℤ, (z:ℚ) = (2:ℚ)^(t (i+P.natDegree)-t i) *
      ∑ j ∈ Finset.range (P.natDegree+1), (P.coeff j:ℚ)*slopeQ t u i (i+j) := by
  have hs (j : ℕ) : ∃ z : ℤ, j ≤ P.natDegree →
      (z:ℚ) = (2:ℚ)^(t (i+P.natDegree)-t i) * slopeQ t u i (i+j) := by
    by_cases hj : j ≤ P.natDegree
    · obtain ⟨z,hz⟩ := slope_clear obs hi hj
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => False.elim (hj h)⟩
  choose z hz using hs
  refine ⟨∑ j ∈ Finset.range (P.natDegree+1), P.coeff j*z j, ?_⟩
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Int.cast_mul, hz _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  ring

/-- Once the terminal observed state is large, the slope part of the
integer equation must vanish, regardless of the number of even steps. -/
theorem slope_sum_zero (obs : Observations X t u b N)
    {y : ℕ → ℚ} {P : ℤ[X]} (hP : act (ratPoly P) y = 0)
    (hr : 0 < r) (hk : P.natDegree ≤ r)
    (hb : coeffSize P ≤ (X 0+1)*2^(6*(b*r)))
    {i : ℕ} (hi : i+P.natDegree ≤ N)
    (he : ∀ j ≤ P.natDegree, y (i+j) = (X (i+j):ℚ))
    (hh : (X 0+1)*2^(9*(b*r)) < X (i+P.natDegree)+1) :
    ∑ j ∈ Finset.range (P.natDegree+1),
      (P.coeff j:ℚ)*slopeQ t u i (i+j) = 0 := by
  let β (l : ℕ) := (X l:ℚ) - slopeQ t u i l * (X i:ℚ)
  let D : ℚ := 2^(t (i+P.natDegree)-t i)
  let C := ((X 0:ℚ)+1)*2^(6*(b*r))
  have hC : 1 ≤ C := by
    have hp : (0:ℚ) < X 0 := by exact_mod_cast obs.pos 0
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have hC' : (coeffSize P:ℚ) ≤ C := by unfold C; exact_mod_cast hb
  have hβ (j : ℕ) (hj : j ≤ P.natDegree) :
      0 ≤ β (i+j) ∧ β (i+j)+1 ≤ 2^(b*r) := by
    have h := obs.error i (i+j) (by omega) (by omega)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (3/2:ℚ) ≤ 2) _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left b (hj.trans hk)))
  have h₁ := act_int_bound P β i (M := 2^(b*r)) (by
    intro j hj
    obtain ⟨hl,hu⟩ := hβ j hj
    rw [abs_of_nonneg hl]
    linarith)
  have hex := (obs.odds i (i+P.natDegree) (by omega) hi).2
  rw [Nat.add_sub_cancel_left] at hex
  refine slope_threshold (Nat.mul_pos obs.stride hr)
    (hex.trans (Nat.mul_le_mul_left b hk)) (D := D) (by unfold D; positivity)
    (by exact_mod_cast (obs.pos i).le : (0:ℚ) ≤ X i) hC (slope_sum_clear obs P hi)
    (h₁.trans (mul_le_mul_of_nonneg_right hC' (by positivity)))
    ?_ (hβ _ le_rfl).2 ?_
  · have h := congrFun hP i
    rw [act_int_range] at h
    rw [Finset.sum_mul, act_int_range, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans h
    intro j hj
    rw [he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    dsimp [β]
    ring
  · unfold C
    rw [mul_assoc, ← pow_add, show 6*(b*r)+3*(b*r) = 9*(b*r) by ring]
    exact_mod_cast hh

/-- The slope sequence on a high subinterval solves the very same recurrence. -/
theorem extend_slopes (obs : Observations X t u b N)
    {y : ℕ → ℚ} {P : ℤ[X]} (hp : LeastFilter y (ratPoly P))
    (hr : 0 < r) (hk : P.natDegree ≤ r)
    (hb : coeffSize P ≤ (X 0+1)*2^(6*(b*r)))
    (he : ∀ j ≤ N-r+P.natDegree, y j = (X j:ℚ))
    {a L : ℕ} (ha : a+L ≤ N-r) (hl : r ≤ L)
    (hh : ∀ j, a ≤ j → j ≤ a+L → (X 0+1)*2^(9*(b*r)) < X j+1) :
    ∃ A : ℕ → ℚ, act (ratPoly P) A = 0 ∧ ∀ j ≤ L, A j = slopeQ t u a (a+j) := by
  let l := L+1-P.natDegree
  let f (j : ℕ) := slopeQ t u a (a+j)
  have hact (i : ℕ) (hi : i < l) : act (ratPoly P) f i = 0 := by
    have hi' : a+i+P.natDegree ≤ a+L := by dsimp [l] at hi; omega
    have hzero := slope_sum_zero obs hp.kills hr hk hb (by omega : a+i+P.natDegree ≤ N)
      (fun j hj => he _ (by omega)) (hh _ (by omega) hi')
    rw [act_int_range]
    apply Eq.trans _ (mul_eq_zero_of_right (slopeQ t u a (a+i)) hzero)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hj' : j ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h₁ : a ≤ a+i := by omega
    have h₂ : a+i ≤ a+i+j := by omega
    have h₃ : a+i+j ≤ N := by omega
    have hrel := slopeQ_mul (obs.clock h₁ (by omega)) (obs.clock h₂ h₃)
      (obs.odds _ _ h₁ (by omega)).1 (obs.odds _ _ h₂ h₃).1
    unfold f
    rw [← Nat.add_assoc, ← hrel]
    ring
  obtain ⟨A,hA,h⟩ := extend_window hp.nonzero f l hact
  rw [ratPoly_degree] at h
  exact ⟨A,hA,fun j hj => h j (by dsimp [l]; omega)⟩

end
end CollatzRank
