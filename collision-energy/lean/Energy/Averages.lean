module

public import Energy.Rows.Projection
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Normalized counting measure and conditional averages on ternary cylinders. -/

namespace Energy
open Finset Function
noncomputable section

abbrev Row := ℕ → ℝ
abbrev Level (n : ℕ) (f : Row) := Periodic f (3^n)

variable {D d : ℕ} {f g : Row}

lemma mean_add (d : ℕ) (f g : Row) :
    rowMean d (fun x => f x + g x) = rowMean d f + rowMean d g := by
  simp only [rowMean, sum_add_distrib, add_div]

lemma mean_sub (d : ℕ) (f g : Row) :
    rowMean d (fun x => f x - g x) = rowMean d f - rowMean d g := by
  simp only [rowMean, sum_sub_distrib, sub_div]

lemma mean_mul (d : ℕ) (a : ℝ) (f : Row) :
    rowMean d (fun x => a * f x) = a * rowMean d f := by
  simp only [rowMean, ← mul_sum, mul_div_assoc]

lemma mean_mul_right (d : ℕ) (f : Row) (a : ℝ) :
    rowMean d (fun x => f x * a) = rowMean d f * a := by
  simp only [rowMean, ← sum_mul, div_mul_eq_mul_div]

@[simp] lemma mean_const (d : ℕ) (a : ℝ) : rowMean d (fun _ => a) = a := by
  simp only [rowMean, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

lemma mean_le (d : ℕ) (h : ∀ i, f i ≤ g i) : rowMean d f ≤ rowMean d g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

lemma mean_nonneg (d : ℕ) (h : ∀ i, 0 ≤ f i) : 0 ≤ rowMean d f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

lemma abs_mean (d : ℕ) (f : Row) :
    |rowMean d f| ≤ rowMean d (fun i => |f i|) := by
  rw [rowMean, rowMean, abs_div, abs_of_pos (by positivity : 0 < (3:ℝ)^d)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

lemma mean_branch (hf : Level d f) :
    rowMean (d+1) (branch f) = rowMean d f / 3 := by
  rw [rowMean, sum_branch hf, rowMean, pow_succ]
  field_simp

lemma mean_double (hf : Level d f) :
    rowMean d (fun i => f (2*i)) = rowMean d f := by
  rw [rowMean, sum_double hf, rowMean]

lemma mean_odd (f : Row) (d : ℕ) (hf : ∀ i, 0 ≤ f i) :
    rowMean d (fun i => f (3*i+1)) ≤ 3 * rowMean (d+1) f := by
  rw [rowMean, rowMean, pow_succ' (3:ℕ), chunks, pow_succ' (3:ℝ),
    ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := single_le_sum
    (s := range 3) (f := fun r => ∑ j ∈ range (3^d), f (r + 3*j))
    (fun r _ => sum_nonneg (fun i _ => hf _)) (mem_range.mpr (by decide : 1 < 3))
  simp only [Nat.add_comm 1] at h
  convert mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3 * (3:ℝ)^d) using 1
  ring

@[simp] theorem mean_rho (d : ℕ) : rowMean d (rho d) = 1 := by
  rw [rowMean,rho_sum,div_self (by positivity)]

lemma level_abs (hf : Level d f) : Level d (fun i => |f i|) :=
  fun i => congrArg abs (hf i)

lemma level_sq (hf : Level d f) : Level d (fun i => f i ^ 2) :=
  fun i => congrArg (fun x : ℝ => x ^ 2) (hf i)

lemma level_prod (hf : Level d f) (hg : Level d g) : Level d (fun i => f i * g i) :=
  fun i => congrArg₂ (· * ·) (hf i) (hg i)

lemma level_sub (hf : Level d f) (hg : Level d g) : Level d (fun i => f i - g i) :=
  fun i => congrArg₂ (· - ·) (hf i) (hg i)

/-- Conditional expectation onto level d, with the source row at D. -/
def coarse (D d : ℕ) (f : Row) (v : ℕ) := rowMean D (slice d v f) * 3^d

lemma coarse_periodic (D d : ℕ) (f : Row) : Level d (coarse D d f) := by
  intro v
  simp only [coarse, rowMean, slice, Nat.add_mod_right]

lemma coarse_add (D d : ℕ) (f g : Row) (v : ℕ) :
    coarse D d (fun x => f x + g x) v = coarse D d f v + coarse D d g v := by
  have e : slice d v (fun x => f x + g x) = fun x => slice d v f x + slice d v g x := by
    funext x
    unfold slice
    split <;> simp
  rw [coarse, e, mean_add, add_mul, coarse, coarse]

lemma coarse_sub (D d : ℕ) (f g : Row) (v : ℕ) :
    coarse D d (fun x => f x - g x) v = coarse D d f v - coarse D d g v := by
  have e : slice d v (fun x => f x - g x) = fun x => slice d v f x - slice d v g x := by
    funext x
    unfold slice
    split <;> simp
  rw [coarse, e, mean_sub, sub_mul, coarse, coarse]

lemma coarse_mul (D d : ℕ) (a : ℝ) (f : Row) (v : ℕ) :
    coarse D d (fun x => a * f x) v = a * coarse D d f v := by
  have e : slice d v (fun x => a * f x) = fun x => a * slice d v f x := by
    funext x
    unfold slice
    split <;> simp
  rw [coarse, e, mean_mul, mul_assoc, coarse]

lemma coarse_nonneg (D d : ℕ) (h : ∀ i, 0 ≤ f i) (v : ℕ) : 0 ≤ coarse D d f v := by
  apply mul_nonneg _ (by positivity)
  apply mean_nonneg
  intro x
  unfold slice
  split
  · exact h x
  exact le_rfl

lemma coarse_abs (D d : ℕ) (f : Row) (v : ℕ) :
    |coarse D d f v| ≤ coarse D d (fun i => |f i|) v := by
  rw [coarse, coarse, abs_mul, abs_of_pos (by positivity : 0 < (3:ℝ)^d)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (abs_mean _ _).trans
  apply mean_le
  intro i
  unfold slice
  split <;> simp

@[simp] lemma coarse_zero (D : ℕ) (f : Row) (v : ℕ) :
    coarse D 0 f v = rowMean D f := by
  simp [coarse, rowMean, slice, Nat.mod_one]

lemma coarse_self (hf : Level d f) : coarse d d f = f := by
  funext v
  have hv := Nat.mod_lt v (by positivity : 0 < (3:ℕ)^d)
  rw [coarse, rowMean, div_mul_cancel₀ _ (by positivity),
    sum_eq_single_of_mem (v % 3^d) (mem_range.mpr hv)]
  · simp only [slice, Nat.mod_eq_of_lt hv, ite_true, hf.map_mod_nat]
  intro b hb he
  rw [slice, Nat.mod_eq_of_lt (mem_range.mp hb), ite_eq_right he]

lemma coarse_stable (h : d ≤ D) (hf : Level d f) : coarse D d f = f := by
  funext v
  exact (congrArg (· * (3:ℝ)^d) (rowMean_stable h
    (slice_periodic le_rfl hf v))).trans (congrFun (coarse_self hf) v)

lemma coarse_rho (h : d ≤ D) : coarse D d (rho D) = rho d := by
  funext v
  have e : slice d v (rho D) = fun i => (3:ℝ)^D * slice d v (prob D) i := by
    funext i
    unfold slice prob
    split
    · rw [mul_div_cancel₀ _ (by positivity)]
    rw [mul_zero]
  rw [coarse, e, mean_mul, rowMean, mul_div_cancel₀ _ (by positivity)]
  change marginal D d v * (3:ℝ)^d = _
  rw [projection h, prob, div_mul_cancel₀ _ (by positivity)]

theorem coarse_mean (D d : ℕ) (f : Row) : rowMean d (coarse D d f) = rowMean D f := by
  have h (i : ℕ) : ∑ v ∈ range (3^d), slice d v f i = f i := by
    have hi := Nat.mod_lt i (by positivity : 0 < (3:ℕ)^d)
    rw [sum_eq_single_of_mem (i % 3^d) (mem_range.mpr hi)]
    · simp only [slice, Nat.mod_eq_of_lt hi, ite_true]
    intro b hb he
    rw [slice, Nat.mod_eq_of_lt (mem_range.mp hb), ite_eq_right (Ne.symm he)]
  unfold coarse
  rw [mean_mul_right, rowMean, div_mul_cancel₀ _ (by positivity)]
  simp only [rowMean, ← sum_div]
  rw [sum_comm]
  simp only [h]

theorem coarse_contraction (D d : ℕ) (f : Row) :
    rowMean d (fun i => |coarse D d f i|) ≤ rowMean D (fun i => |f i|) := by
  exact (mean_le d (coarse_abs D d f)).trans_eq (coarse_mean D d _)

lemma rho_child (n v : ℕ) : rho (n+1) v ≤ 3 * rho n v := by
  have e := congrFun (coarse_rho n.le_succ) v
  have ha := Nat.mod_lt v (by positivity : 0 < (3:ℕ)^(n+1))
  have hb : v % 3^(n+1) % 3^n = v % 3^n :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 n.le_succ)
  have h := single_le_sum (s := range (3^(n+1))) (f := slice n v (rho (n+1)))
    (fun i _ => by unfold slice; split; exact rho_nonneg _ _; exact le_rfl)
    (mem_range.mpr ha)
  rw [slice, ite_eq_left hb, (rho_periodic (n+1)).map_mod_nat] at h
  rw [← e, coarse, rowMean, pow_succ (3:ℝ)]
  field_simp
  simpa using h

end
end Energy

/-! Finite averages over residues. -/

namespace Energy
open Finset
noncomputable section

theorem sum_residues {q : ℕ} [NeZero q] (f : ℕ → ℝ) :
    ∑ i ∈ range q, f i = ∑ x : ZMod q, f x.val := by
  symm
  refine sum_bij (fun x _ => x.val) (fun _ _ => mem_range.mpr (ZMod.val_lt _)) ?_ ?_
    (fun _ _ => rfl)
  · intro x _ y _ h
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod q) h
  · intro i hi
    exact ⟨i,mem_univ _,by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]⟩

lemma mean_residues (d : ℕ) (f : ℕ → ℝ) :
    rowMean d f = (∑ x : ZMod (3^d), f x.val) / 3^d := by
  rw [rowMean,sum_residues]

lemma value_reduce {d : ℕ} {f : ℕ → ℝ} (hf : Level d f) (m : ℕ) (hd : d ≤ m)
    (Y : ZMod (3^m)) :
    f ((ZMod.castHom (pow_dvd_pow 3 hd) (ZMod (3^d)) Y).val) = f Y.val := by
  have he : ZMod.castHom (pow_dvd_pow 3 hd) (ZMod (3^d)) Y = (Y.val : ZMod (3^d)) := by
    conv => lhs; arg 2; rw [← ZMod.natCast_zmod_val Y]
    rw [map_natCast]
  rw [he,ZMod.val_natCast,hf.map_mod_nat]

end
end Energy
