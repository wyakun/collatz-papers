module

public import CollatzRank.ShortRelation
public import CollatzRank.PeakHeight

/-! A rank bound for the two weighted parity tables of a positive integer shortcut orbit. -/

@[expose] public section
namespace CollatzRank

open Real

noncomputable def tableRank (x : ℤ) (o : Bool) (N : ℕ) : ℕ :=
  centralRank (fun t => (table x o t:ℚ)) N

noncomputable def minTableRank (x : ℤ) (N : ℕ) : ℕ :=
  min (tableRank x false N) (tableRank x true N)

theorem evenCount_window (x : ℤ) (t i : ℕ) :
    evenCount x t ≤ evenCount x (t+i) ∧ evenCount x (t+i) ≤ evenCount x t + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, evenCount]
    split <;> omega

/-- Normalizing row t divides out 3 to the power E_t for the odd table,
and 3 to the power E_t+1 for the even table. -/
theorem table_rows (x : ℤ) (o : Bool) (t d : ℕ) :
    ∃ s : ℚ, ∃ u : Fin (d+1) → ℕ, (∀ j, u j ≤ 3^d) ∧
      ∀ j, (table x o (t+j.val):ℚ) = s * u j := by
  let a (j : Fin (d+1)) : ℕ := 3^(evenCount x (t+j.val) - evenCount x t)
  let u (j : Fin (d+1)) :=
    if orbit x (t+j.val) % 2 = 0 then (if o then 0 else a j)
    else (if o then a j else 0)
  refine ⟨(3:ℚ)^evenCount x t * (if o then 1 else 3), u, ?_, ?_⟩
  · intro j
    have he := evenCount_window x t j.val
    have ha : a j ≤ 3^d := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [u]
    split_ifs <;> omega
  · intro j
    have he := (evenCount_window x t j.val).1
    have ha : (scale3 x (t+j.val):ℚ) = (3:ℚ)^evenCount x t * (a j:ℚ) := by
      dsimp [scale3, a]
      push_cast
      rw [← pow_add, Nat.add_sub_of_le he]
    cases o <;> by_cases h : orbit x (t+j.val) % 2 = 0 <;>
      simp only [table, u, h, Bool.false_eq_true, ite_false, ite_true] <;> simp [ha]
    ring

theorem table_short_relation (x : ℤ) (o : Bool) {N r : ℕ}
    (hd : 2*r < N) (hr : tableRank x o N ≤ r) :
    ∃ p : List ℤ, p.length = 2*r+1 ∧ 0 < weight p ∧
       weight p ≤ (2*(r:ℤ)+1)^2*3^(2*r) ∧
       ∀ t < N-2*r, applyAt p (table x o) t = 0 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using double_rank_relation (table x o) hd hr
    (by positivity : 0 < (3:ℕ)^(2*r)) (fun t _ => table_rows x o t (2*r))

theorem table_peak_height (o : Bool) {x : ℤ} (hx : 0 < x) {N r : ℕ}
    (hr : tableRank x o N ≤ r) :
    ∀ j ≤ N, logb 2 (orbit x j) ≤
      logb 2 3 * logb 2 ((x:ℝ)+1) + 4 * logb 2 3 * r + 2 * logb 2 (2*(r:ℝ)+1) := by
  have hb : (1:ℝ) < 2 := by norm_num
  intro j hj
  by_cases hd : 2*r < N
  · obtain ⟨p, hlen, hp, hB, hrec⟩ := table_short_relation x o hd hr
    have h := shortcut_peak_height o hx hlen hp hrec j hj
    have he : (weight p:ℝ) ≤ (2*(r:ℝ)+1)^2*3^(2*r) := by exact_mod_cast hB
    have he' := logb_le_logb_of_le hb (by exact_mod_cast hp) he
    rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow] at he'
    push_cast at h he'
    linarith
  · have hjr : (j:ℝ) ≤ 2*r := by exact_mod_cast (show j ≤ 2*r by omega)
    have hγ := logb_le_logb_of_le hb (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)
    rw [logb_self_eq_one hb] at hγ
    have hx' : (0:ℝ) < x := by exact_mod_cast hx
    have h₀ := logb_nonneg hb (show 1 ≤ (x:ℝ)+1 by linarith)
    have hr₀ : (0:ℝ) ≤ r := by positivity
    have hB := logb_nonneg hb (show 1 ≤ 2*(r:ℝ)+1 by linarith)
    refine (orbit_log_bound hx j).trans ?_
    linarith [mul_nonneg (sub_nonneg.mpr hγ) h₀, mul_le_mul_of_nonneg_left hjr
      (sub_nonneg.mpr hγ), mul_nonneg (sub_nonneg.mpr hγ) hr₀]

/-- The weighted peak bound, simultaneously for every j from 0 to N, including both ends. -/
theorem rank_peak_height {x : ℤ} (hx : 0 < x) (N : ℕ) :
    ∀ j ≤ N, logb 2 (orbit x j) ≤ logb 2 3 * logb 2 ((x:ℝ)+1) +
      4 * logb 2 3 * minTableRank x N + 2 * logb 2 (2*(minTableRank x N:ℝ)+1) := by
  unfold minTableRank
  rcases le_total (tableRank x false N) (tableRank x true N) with h | h
  · rw [min_eq_left h]
    exact table_peak_height false hx le_rfl
  · rw [min_eq_right h]
    exact table_peak_height true hx le_rfl

end CollatzRank
