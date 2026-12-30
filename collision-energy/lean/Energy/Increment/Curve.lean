module

public import Energy.Increment.Quadratic

@[expose] public section

/-! Comparison of the linear and quadratic coefficients at neighboring
starting levels. A separate one-sided estimate for each sign avoids
any regularity assumption on the distribution of the phases. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real
noncomputable section

def secondAt (p : ℕ → Row) (k : ℕ) (u : ℝ) :=
  integrate p k (fun v => phaseSum k u (value k v)^2)

def secondBias (p : ℕ → Row) (k : ℕ) (u : ℝ) := secondAt p k u - k

def curve (p : ℕ → Row) (k : ℕ) (s t u : ℝ) :=
  s*phaseMean p k u + t*secondBias p k u

variable {p : ℕ → Row} {k : ℕ} {s t δ : ℝ}

lemma curve_eq (hp : Family p) (k : ℕ) (s t u : ℝ) : curve p k s t u =
    integrate p k (fun v => quad s t (phaseSum k u (value k v))-t*k) := by
  unfold curve phaseMean secondBias secondAt quad
  rw [sub,add,mul,mul,const hp]
  ring

lemma secondBias_bound (hp : Family p) (k : ℕ) (u : ℝ) :
    |secondBias p k u| ≤ boxSize k^2 + k := by
  rw [secondBias]
  apply (abs_sub _ _).trans
  refine add_le_add (abs_int hp k (fun v => ?_)) (le_of_eq (abs_of_nonneg (Nat.cast_nonneg k)))
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  simpa using stair_box (k := k) u (v := v) le_rfl zero_le_one

lemma soft_compare (hp : Family p) (hs : |s| = 1) (ht : safe k t)
    (hd : 0 < δ) (hu : δ ≤ 1) (u : ℝ) :
    (0 ≤ s → curve p k s t u ≤ smoothScore p k s t δ u ∧
      smoothScore p k s t δ u ≤ curve p k s t (u-δ) + 2*δ) ∧
    (s ≤ 0 → curve p k s t (u-δ) ≤ smoothScore p k s t δ u + 2*δ ∧
      smoothScore p k s t δ u ≤ curve p k s t u) := by
  let raw (w : ℝ) (v : ℕ) := quad s t (phaseSum k w (value k v))-t*k
  let softRow (v : ℕ) := testQuad k s t δ u (value k v)
  let shifted (v : ℕ) := quad s t (phaseSum k (u-δ) (value k v)+δ)-t*k
  have hb (w : ℝ) (v : ℕ) : |phaseSum k w (value k v)| ≤ boxSize k := by
    simpa using stair_box (k := k) w (v := v) le_rfl zero_le_one
  have hb' (v : ℕ) := stair_box (k := k) (u-δ) (v := v) hd.le hu
  have hc (v : ℕ) := soft_box hd hu u (cell_bound k v)
  have he : |integrate p k shifted - integrate p k (raw (u-δ))| ≤ 2*δ := by
    apply int_error hp
    intro v
    unfold shifted raw
    rw [sub_sub_sub_cancel_right]
    exact (quad_lip hs ht (hb' v) (hb _ _)).trans_eq (by
      rw [add_sub_cancel_left,abs_of_pos hd])
  have h (v : ℕ) := soft_bracket hd k u (value k v)
  rw [curve_eq hp,curve_eq hp]
  change (0 ≤ s → integrate p k (raw u) ≤ integrate p k softRow ∧
      integrate p k softRow ≤ integrate p k (raw (u-δ)) + 2*δ) ∧
    (s ≤ 0 → integrate p k (raw (u-δ)) ≤ integrate p k softRow + 2*δ ∧
      integrate p k softRow ≤ integrate p k (raw u))
  constructor
  · intro h0
    have hh : integrate p k softRow ≤ integrate p k shifted :=
      mono hp fun v => sub_le_sub_right (quad_order hs ht (hc v) (hb' v)
        (mul_le_mul_of_nonneg_left (h v).2 h0)) _
    exact ⟨mono hp fun v => sub_le_sub_right (quad_order hs ht (hb u v) (hc v)
      (mul_le_mul_of_nonneg_left (h v).1 h0)) _,by linarith [(abs_le.mp he).2]⟩
  intro h0
  have hh : integrate p k shifted ≤ integrate p k softRow :=
    mono hp fun v => sub_le_sub_right (quad_order hs ht (hb' v) (hc v)
      (mul_le_mul_of_nonpos_left (h v).2 h0)) _
  exact ⟨by linarith [(abs_le.mp he).1],mono hp fun v => sub_le_sub_right
    (quad_order hs ht (hc v) (hb u v) (mul_le_mul_of_nonpos_left (h v).1 h0)) _⟩

lemma curve_compare (hp : Family p) {l : ℕ} (hs : |s| = 1) (hk : safe k t) (hl : safe l t)
    (hd : 0 < δ) (hu : δ ≤ 1) {E : ℝ}
    (he : ∀ u, |smoothScore p k s t δ u - smoothScore p l s t δ u| ≤ E) (u : ℝ) :
    ∃ v, curve p k s t u ≤ curve p l s t v + (E + 2*δ) := by
  rcases le_total 0 s with h|h
  · refine ⟨u-δ,?_⟩
    linarith only [((soft_compare hp hs hk hd hu u).1 h).1,
      ((soft_compare hp hs hl hd hu u).1 h).2,(abs_le.mp (he u)).2]
  refine ⟨u+δ,?_⟩
  have hh := ((soft_compare hp hs hk hd hu (u+δ)).2 h).1
  rw [add_sub_cancel_right] at hh
  linarith only [hh,((soft_compare hp hs hl hd hu (u+δ)).2 h).2,(abs_le.mp (he (u+δ))).2]

def extremum (p : ℕ → Row) (k : ℕ) (s : ℝ) := ⨆ u : ℝ, s*phaseMean p k u

lemma extremum_le {R : ℝ} (h : ∀ u, s*phaseMean p k u ≤ R) : extremum p k s ≤ R :=
  ciSup_le h

lemma extremum_ge (hp : Family p) (k : ℕ) (s u : ℝ) :
    s*phaseMean p k u ≤ extremum p k s := by
  apply le_ciSup (f := fun v => s*phaseMean p k v) _ u
  refine ⟨|s| *((rangeSlope+2)*scale k),?_⟩
  rintro _ ⟨v,rfl⟩
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (phaseMean_bound hp k v) (abs_nonneg _)

end
end Energy.Increment.Grid
