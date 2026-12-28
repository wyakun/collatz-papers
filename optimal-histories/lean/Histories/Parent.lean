module

public import Histories.Labels

/-! Parent rows, last exponents and lifts. These estimates avoid sorting the margins of siblings. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def parent (n x : ℕ) := U^[n] x % (2*3^n)
def liftNo (n x : ℕ) := U^[n] x / (2*3^n)
def lastGap (n x : ℕ) := exponent (U^[n] x)

lemma parent_eq (n x : ℕ) :
    parent n x + (2*3^n)*liftNo n x = U^[n] x := Nat.mod_add_div _ _

lemma parent_mod (n x : ℕ) : U^[n] x ≡ parent n x [MOD 3^n] :=
  Nat.ModEq.of_dvd (dvd_mul_left _ 2) (Nat.mod_mod _ _).symm

lemma parent_row (hx : x%2 = 1) (n : ℕ) : parent n x ∈ rows n := by
  rw [mem_rows,parent, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _),odd_iter hx]
  exact ⟨Nat.mod_lt _ (by positivity),rfl⟩

lemma jump_parent (n x : ℕ) : jump n (U^[n] x) = jump n (parent n x) := by
  have h := parent_mod n x
  rw [jump,jump,table_period h,table_period (h.of_dvd (pow_dvd_pow 3 (Nat.sub_le n 1)))]

lemma parent_active (hn : 0 < n) (hx : x ∈ labels (n+1)) : parent n x ∈ active n := by
  have hp := (mem_labels.mp hx).1.prefix hn
  have hy := parent_row hp.1 n
  rw [mem_active, and_iff_right hy, inc_pos_iff (mem_rows.mp hy).2, ← jump_parent]
  exact (inc_pos_iff (odd_iter hp.1 n)).mp hp.pos

lemma last_eq (n x : ℕ) :
    2^lastGap n x*U^[n+1] x = 3*U^[n] x + 1 := by
  rw [iterate_succ_apply']; exact exponent_eq _

lemma gap_pos (hx : x%2 = 1) (n : ℕ) : 0 < lastGap n x := exp_pos' (odd_iter hx n)

lemma gap_le (hx : Win (n+1) x) : lastGap n x ≤ n+3 := by
  by_contra! h
  have h₁ := big_gap (actual hx.1 n) le_rfl (show n+4 ≤ lastGap n x from h)
  have h₂ := table_floor n (unit_end (last_eq n x))
  rw [← hx.2.1,bias_succ] at h₂
  exact h₁.not_ge h₂

lemma rows_unique (hx : x ∈ rows n) (hy : y ∈ rows n) (he : x ≡ y [MOD 3^n]) :
    x = y := by
  obtain ⟨hx,hxo⟩ := mem_rows.mp hx
  obtain ⟨hy,hyo⟩ := mem_rows.mp hy
  have h₂ : x ≡ y [MOD 2] := hxo.trans hyo.symm
  have h := (Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 2 3).pow_right n)).mp ⟨h₂,he⟩
  exact h.eq_of_lt_of_lt hx hy

theorem child_unique (hx : x ∈ labels (n+1)) (hz : z ∈ labels (n+1))
    (hp : parent n x = parent n z) (ha : lastGap n x = lastGap n z) : x = z := by
  have h₁ := parent_mod n x
  rw [hp] at h₁
  have h₂ := h₁.trans (parent_mod n z).symm
  have h₃ := (h₂.mul_left' 3).add_right 1
  rw [← last_eq, ← last_eq, ha, ← pow_succ'] at h₃
  have h₄ := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left (n+1)).pow_right (lastGap n z)) h₃
  exact row_unique (mem_labels.mp hx).1 (mem_labels.mp hz).1
    (rows_unique (mem_active.mp (mem_labels'.mp hx).2).1
      (mem_active.mp (mem_labels'.mp hz).2).1 h₄)

lemma lift_unique (hx : x ∈ labels (n+1)) (hz : z ∈ labels (n+1))
    (hp : parent n x = parent n z) (hj : liftNo n x = liftNo n z) : x = z := by
  have h : U^[n] x = U^[n] z := by
    rw [← parent_eq n x,← parent_eq n z,hp,hj]
  exact child_unique hx hz hp (congrArg exponent h)

lemma lift_pos (hn : 0 < n) (hx : x ∈ fresh n) : 0 < liftNo n x :=
  Nat.div_pos ((fresh_iff hn).mp hx).2 (by positivity)

lemma lift_mod (hp : parent n x = parent n z) (hx : k < lastGap n x)
    (hz : k < lastGap n z) : liftNo n x ≡ liftNo n z [MOD 2^k] := by
  have h : 3*U^[n] x+1 ≡ 3*U^[n] z+1 [MOD 2^(k+1)] := by
    rw [← last_eq,← last_eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 hx) _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 hz) _)).symm
  have he := Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 2 3).pow_left (k+1)) (h.add_right_cancel' 1)
  rw [← parent_eq n x,← parent_eq n z,hp,pow_succ',mul_assoc,mul_assoc] at he
  have hc := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) (he.add_left_cancel' _)
  exact Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left k).pow_right n) hc

theorem jump_child (hn : 0 < n) (hx : Win (n+1) x) :
    jump (n+1) (U^[n+1] x) ≤ scale (lastGap n x) * jump n (parent n x) := by
  have h₀ := hx.prefix hn
  obtain ⟨z,k,g,hk,h⟩ := table_attains (odd_iter hx.1 n) (n-1)
  have h' := h.snoc (odd_iter hx.1 (n+1)) (gap_pos hx.1 n) (last_eq n x)
  have ht := h'.le_table (show k+1 ≤ n by omega)
  rw [jump, Nat.add_sub_cancel,← hx.2.1,bias_succ,← jump_parent,jump,← h₀.2.1]
  simp only [up, scale, lastGap, div_eq_mul_inv] at ht ⊢
  linarith only [ht]

theorem arrival_cost (hn : 0 < n) (hx : x ∈ fresh n) :
    score (n+1) x ≤ jump n (parent n x) / (2 * 3^n) * (1/(liftNo n x:ℝ)) := by
  have hw := (mem_labels.mp ((fresh_iff hn).mp hx).1).1
  have hp := hw.prefix hn
  have h₁ := real_pos (odd_iter hp.1 n)
  have h₂ := table_lt (odd_iter hp.1 n) n
  have h₃ := table_lt (odd_iter hp.1 n) (n-1)
  have hj : (0:ℝ) < liftNo n x := by exact_mod_cast lift_pos hn hx
  have he : (parent n x:ℝ) + 2*3^n*liftNo n x = U^[n] x := by exact_mod_cast parent_eq n x
  have ht := table_lt (mem_rows.mp (parent_row hp.1 n)).2 n
  rw [← table_period (parent_mod n x)] at ht
  have hb : (2:ℝ) * 3^n * liftNo n x ≤ U^[n] x - table n (U^[n] x) := by
    linarith only [he,ht]
  apply (score_anti hn 1 x).trans
  rw [hp.score_eq,inc_eq (odd_iter hp.1 n),← jump_parent]
  refine (log_le_sub_one_of_pos (div_pos (sub_pos.mpr h₃) (sub_pos.mpr h₂))).trans ?_
  rw [div_sub_one (sub_pos.mpr h₂).ne',sub_sub_sub_cancel_left, one_div, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (jump_nn (odd_iter hp.1 n) n) (by positivity) hb

end
end Collatz.Histories
