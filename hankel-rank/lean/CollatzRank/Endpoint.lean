module

public import CollatzRank.ShiftFilter

/-! The endpoint estimate for a filtered recurrence. All inequalities are integral. -/

@[expose] public section
namespace CollatzRank

variable {q : ℤ} {z b S : ℕ → ℤ} {N d t : ℕ}

theorem applyAt_step (p : List ℤ)
    (step : ∀ j < N, q*z (j+1) = (q+1)*z j + b j)
    (ht : t + p.length ≤ N) :
    q*applyAt p z (t+1) = (q+1)*applyAt p z t + applyAt p b t := by
  induction p generalizing t with
  | nil => simp [applyAt]
  | cons v vs ih =>
    simp only [List.length_cons] at ht
    have h := ih (t := t+1) (by omega)
    simp only [applyAt]
    linear_combination v * step t (by omega) + h

theorem endpoint_error (hq : 1 ≤ q)
    (step : ∀ j < N, q*z (j+1) = (q+1)*z j + b j)
    (scale : Monotone S) (hb : ∀ j < N, |b j| ≤ S (j+1))
    (ht : t+d ≤ N) :
    |(q+1)^d*z t-q^d*z (t+d)| ≤ ((q+1)^d-q^d)*S (t+d) := by
  have hq0 : 0 ≤ q := by omega
  induction d with
  | zero => simp
  | succ d ih =>
    have hsub : 0 ≤ (q+1)^d-q^d :=
      sub_nonneg.mpr (pow_le_pow_left₀ hq0 (by omega) d)
    have h₁ := (ih (by omega)).trans
        (mul_le_mul_of_nonneg_left (scale (show t+d ≤ t+d+1 by omega)) hsub)
    have he :
        (q+1)^(d+1)*z t-q^(d+1)*z (t+d+1)
          = (q+1)*((q+1)^d*z t-q^d*z (t+d))-q^d*b (t+d) := by
      simp only [pow_succ]
      linear_combination -q^d * step (t+d) (by omega)
    rw [← Nat.add_assoc, he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ q+1 by omega),
      abs_of_nonneg (pow_nonneg hq0 d)]
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by omega : 0 ≤ q+1))
      (mul_le_mul_of_nonneg_left (hb (t+d) (by omega)) (pow_nonneg hq0 d))).trans ?_
    rw [pow_succ, pow_succ]
    exact le_of_eq (by ring)

theorem applyAt_error (hq : 1 ≤ q)
    (step : ∀ j < N, q*z (j+1) = (q+1)*z j + b j)
    (scale : Monotone S) (hs : ∀ j, 0 ≤ S j) (hb : ∀ j < N, |b j| ≤ S (j+1))
    {p : List ℤ} (hlen : p.length = d+1) (ht : t+d ≤ N) :
    |(q+1)^d*applyAt p z t-symbol q p*z (t+d)| ≤
       (q+1)^d*weight p*S (t+d) := by
  have hq0 : 0 ≤ q := by omega
  induction d generalizing t p with
  | zero =>
    cases p with
    | nil => simp at hlen
    | cons v vs =>
      have hv : vs = [] := by simpa using hlen
      subst vs
      simp [applyAt, symbol, weight, mul_nonneg (abs_nonneg v) (hs t)]
  | succ d ih =>
    cases p with
    | nil => simp at hlen
    | cons v vs =>
      have hv : vs.length = d+1 := by simpa using hlen
      have h₁ := endpoint_error hq step scale hb ht
      have h₂ := ih (t := t+1) hv (by omega)
      rw [show t+1+d = t+(d+1) by omega] at h₂
      have he : (q+1)^(d+1)*applyAt (v::vs) z t-symbol q (v::vs)*z (t+(d+1)) =
          v*((q+1)^(d+1)*z t-q^(d+1)*z (t+(d+1))) +
          (q+1)*((q+1)^d*applyAt vs z (t+1)-symbol q vs*z (t+(d+1))) := by
        simp only [applyAt, symbol, hv, pow_succ]
        ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ q+1 by omega)]
      refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg v))
        (mul_le_mul_of_nonneg_left h₂ (by omega : 0 ≤ q+1))).trans ?_
      have he' := mul_nonneg (mul_nonneg (abs_nonneg v) (pow_nonneg hq0 (d+1))) (hs (t+(d+1)))
      rw [weight, pow_succ, pow_succ]
      rw [pow_succ] at he'
      linarith

/-- A nonzero relation of width d on the forcing controls all endpoints from d onwards.
The finite hypothesis covers exactly N-d equations, including the last available one. -/
theorem filtered_endpoint (hq : 1 ≤ q)
    (step : ∀ j < N, q*z (j+1) = (q+1)*z j + b j)
    (scale : Monotone S) (hs : ∀ j, 0 ≤ S j) (hb : ∀ j < N, |b j| ≤ S (j+1))
    {U : ℤ} (hu : 0 ≤ U) (hz₀ : ∀ i ≤ d, |z i| ≤ U)
    (hb₀ : ∀ i < d, |b i| ≤ U)
    {p : List ℤ} (hlen : p.length = d+1) (hp : 0 < weight p)
    (hd : d ≤ N) (recP : ∀ t < N-d, applyAt p b t = 0)
    (small : weight p * U < q^(N-d)) :
    ∀ j, d ≤ j → j ≤ N → |z j| ≤ (q+1)^d * weight p * S j := by
  have hq' : 0 < q := by omega
  have hq1 : 1 ≤ q+1 := by omega
  -- If the symbol is nonzero, apply the endpoint error estimate directly.
  suffices ∀ (l : ℕ) (g : List ℤ), l ≤ d → g.length = l+1 → 0 < weight g →
      weight g ≤ weight p → symbol q g ≠ 0 →
      (∀ t < N-l, applyAt g b t = 0) →
      ∀ j, d ≤ j → j ≤ N → |z j| ≤ (q+1)^d * weight p * S j by
    have reduce : ∀ (l : ℕ) (g : List ℤ), l ≤ d → g.length = l+1 → 0 < weight g →
        weight g ≤ weight p → (∀ t < N-l, applyAt g b t = 0) →
        ∀ j, d ≤ j → j ≤ N → |z j| ≤ (q+1)^d * weight p * S j := by
      intro l
      induction l with
      | zero =>
        intro g hld hgl hgp hgw hr
        apply this _ _ hld hgl hgp hgw _ hr
        cases g with
        | nil => simp at hgl
        | cons v vs =>
          have hvs : vs = [] := by simpa using hgl
          subst vs
          simpa [symbol] using (show v ≠ 0 from by
            intro h
            simp [weight, h] at hgp)
      | succ l ih =>
        intro g hld hgl hgp hgw hr
        by_cases hz : symbol q g = 0
        · have hgn : g ≠ [] := by intro h; simp [h] at hgl
          obtain ⟨f, hfl, hfw, hfg, hfe⟩ := remove_symbol_root hq hgn hz
          have hfp : 0 < weight f := by
            by_contra! hc
            exact (not_le.mpr hgp) (hfg.trans
              (mul_nonpos_of_nonneg_of_nonpos (by omega) hc))
          have hfr : ∀ t ≤ N-(l+1), applyAt f b t = 0 := by
            apply geometric_zero hq
            · intro i hi
              exact sub_eq_zero.mp ((hfe b i).symm.trans (hr i hi))
            · have hbound : |applyAt f b 0| ≤ weight f * U :=
                applyAt_bound _ (fun i hi => hb₀ (0+i) (by omega))
              exact lt_of_le_of_lt (hbound.trans
                (mul_le_mul_of_nonneg_right (hfw.trans hgw) hu))
                (small.trans_le (pow_le_pow_right₀ hq (by omega)))
          exact ih f (by omega) (by omega) hfp (hfw.trans hgw)
            (fun i hi => hfr i (by omega))
        · exact this _ _ hld hgl hgp hgw hz hr
    exact reduce d p le_rfl hlen hp le_rfl recP
  intro l g hld hgl hgp hgw hsym hr j hj hjN
  have hall : ∀ t ≤ N-l, applyAt g z t = 0 := by
    apply geometric_zero hq
    · intro t ht
      rw [applyAt_step g step (by omega), hr t ht, add_zero]
    · have hbound : |applyAt g z 0| ≤ weight g * U :=
        applyAt_bound _ (fun i hi => hz₀ (0+i) (by omega))
      exact lt_of_le_of_lt (hbound.trans (mul_le_mul_of_nonneg_right hgw hu))
        (small.trans_le (pow_le_pow_right₀ hq (by omega)))
  have he := applyAt_error hq step scale hs hb (t := j-l) hgl (by omega)
  rw [hall _ (by omega), Nat.sub_add_cancel (by omega : l ≤ j), mul_zero, zero_sub,
    abs_neg, abs_mul] at he
  have hs1 : 1 ≤ |symbol q g| := by
    have h : 0 < |symbol q g| := abs_pos.mpr hsym
    omega
  refine le_trans (show |z j| ≤ |symbol q g| * |z j| from
    le_mul_of_one_le_left (abs_nonneg _) hs1) (he.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ hq1 hld) hgw hgp.le (by positivity)) (hs _)

end CollatzRank
