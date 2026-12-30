module

public import CollatzRank.Endpoint

/-! The shortcut map and its two weighted tables.
For positive x, orbit x i is positive. false selects the even table, true the odd table. -/

@[expose] public section
namespace CollatzRank

def orbit (x : ℤ) : ℕ → ℤ
  | 0 => x
  | i+1 => if orbit x i % 2 = 0 then orbit x i / 2 else (3*orbit x i+1)/2

def evenCount (x : ℤ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if orbit x i % 2 = 0 then evenCount x i+1 else evenCount x i

def scale3 (x : ℤ) (i : ℕ) : ℤ := 3^evenCount x i

def table (x : ℤ) (oddOnly : Bool) (i : ℕ) : ℤ :=
  if oddOnly then (if orbit x i % 2 = 0 then 0 else scale3 x i)
  else (if orbit x i % 2 = 0 then 3*scale3 x i else 0)

def lifted (x : ℤ) (oddOnly : Bool) (i : ℕ) : ℤ :=
  scale3 x i * (orbit x i + if oddOnly then 0 else 1)

theorem orbit_add (x : ℤ) (i j : ℕ) :
    orbit x (i+j) = orbit (orbit x i) j := by
  induction j with
  | zero => simp [orbit]
  | succ j ih => rw [← Nat.add_assoc, orbit, ih, orbit]

variable {x : ℤ} (o : Bool)

theorem orbit_pos (hx : 0 < x) (i : ℕ) : 0 < orbit x i := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [orbit]; split <;> omega

theorem orbit_growth (hx : 0 < x) (i : ℕ) :
    2^i * (orbit x i + 1) ≤ 3^i * (x+1) := by
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    have hn := orbit_pos hx i
    have hstep : 2*(orbit x (i+1)+1) ≤ 3*(orbit x i+1) := by
      rw [orbit]; split <;> omega
    rw [pow_succ, pow_succ]
    linear_combination (2:ℤ)^i * hstep + 3 * ih

theorem scale3_pos (x : ℤ) (i : ℕ) : 0 < scale3 x i := by
  unfold scale3
  positivity

theorem scale3_step (x : ℤ) (i : ℕ) :
    scale3 x (i+1) =
      if orbit x i % 2 = 0 then 3*scale3 x i else scale3 x i := by
  simp only [scale3, evenCount]
  split <;> simp [pow_succ, mul_comm]

theorem scale3_mono (x : ℤ) : Monotone (scale3 x) := by
  apply monotone_nat_of_le_succ
  intro i
  have := scale3_pos x i
  rw [scale3_step]
  split <;> omega

theorem lifted_step (x : ℤ) (i : ℕ) :
    2*lifted x o (i+1) = 3*lifted x o i + table x o i := by
  by_cases he : orbit x i % 2 = 0
  · have h : 2*orbit x (i+1) = orbit x i := by rw [orbit, ite_eq_left he]; omega
    cases o <;> simp only [lifted, table, scale3_step, ite_eq_left he, Bool.false_eq_true, ite_false,
      ite_true] <;> linear_combination 3 * scale3 x i * h
  · have h : 2*orbit x (i+1) = 3*orbit x i+1 := by rw [orbit, ite_eq_right he]; omega
    cases o <;> simp only [lifted, table, scale3_step, ite_eq_right he, Bool.false_eq_true, ite_false,
      ite_true] <;> linear_combination scale3 x i * h

theorem table_step_bound (x : ℤ) (i : ℕ) : |table x o i| ≤ scale3 x (i+1) := by
  have := scale3_pos x i
  rw [table, scale3_step, abs_le]
  split_ifs <;> omega

theorem lifted_ceiling (hx : 0 < x) (i : ℕ) :
    scale3 x i * (orbit x i+1) ≤ 2^i * (x+1) := by
  induction i with
  | zero => simp [scale3, evenCount, orbit]
  | succ i ih =>
    have hn := orbit_pos hx i
    have hS := (scale3_pos x i).le
    rw [scale3_step, pow_succ]
    split
    · rename_i he
      have hs : 3*(orbit x (i+1)+1) ≤ 2*(orbit x i+1) := by
        rw [orbit, ite_eq_left he]
        omega
      linear_combination (mul_le_mul_of_nonneg_left hs hS) + 2*ih
    · rename_i he
      have hs : orbit x (i+1)+1 ≤ 2*(orbit x i+1) := by
        rw [orbit, ite_eq_right he]
        omega
      linear_combination (mul_le_mul_of_nonneg_left hs hS) + 2*ih

theorem lifted_abs (hx : 0 < x) (i : ℕ) :
    |lifted x o i| ≤ 2^i * (x+1) := by
  have hn := orbit_pos hx i
  have hs := scale3_pos x i
  have hn' := mul_nonneg hs.le hn.le
  have he := lifted_ceiling hx i
  rw [abs_le, lifted]
  split <;> constructor <;> linarith

theorem table_abs (hx : 0 < x) (i : ℕ) : |table x o i| ≤ 2^i * (x+1) := by
  have hn := orbit_pos hx i
  have hs := scale3_pos x i
  have hp : (0:ℤ) ≤ 2^i * (x+1) := by positivity
  have he := lifted_ceiling hx i
  by_cases h : orbit x i % 2 = 0
  · have hn' : 2 ≤ orbit x i := by omega
    have hz := mul_le_mul_of_nonneg_left hn' hs.le
    rw [abs_le, table]
    simp only [ite_eq_left h]
    split <;> constructor <;> linarith
  · have hz := mul_nonneg hs.le hn.le
    rw [abs_le, table]
    simp only [ite_eq_right h]
    split <;> constructor <;> linarith

/-- Arithmetic alternative for weighted tables. The second branch holds at every end time. -/
theorem shortcut_alternative (hx : 0 < x) {N d : ℕ} {p : List ℤ}
    (hd : d < N) (hlen : p.length = d+1) (hp : 0 < weight p)
    (recP : ∀ t < N-d, applyAt p (table x o) t = 0) :
    2^(N-d) ≤ weight p * (2^d * (x+1)) ∨
    ∀ j, d ≤ j → j ≤ N → orbit x j ≤ 3^d * weight p := by
  refine or_iff_not_imp_left.mpr ?_
  intro h j hj hjN
  have hU {i : ℕ} (hi : i ≤ d) : (2:ℤ)^i*(x+1) ≤ 2^d*(x+1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) hi) (by omega)
  have upper := filtered_endpoint (q := 2) (z := lifted x o) (b := table x o)
      (S := scale3 x) (N := N) (d := d) (by decide)
      (fun i _ => lifted_step o x i) (scale3_mono x) (fun i => (scale3_pos x i).le)
      (fun i _ => table_step_bound o x i) (U := 2^d*(x+1)) (by positivity)
      (fun i hi => (lifted_abs o hx i).trans (hU hi))
      (fun i hi => (table_abs o hx i).trans (hU hi.le))
      hlen hp hd.le recP (lt_of_not_ge h) j hj hjN
  have hs := scale3_pos x j
  apply le_of_mul_le_mul_left _ hs
  rw [mul_comm _ ((3:ℤ)^d * weight p)]
  refine le_trans ?_ ((le_abs_self _).trans upper)
  rw [lifted]
  apply mul_le_mul_of_nonneg_left _ hs.le
  split <;> omega

end CollatzRank
