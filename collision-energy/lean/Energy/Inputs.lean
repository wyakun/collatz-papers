module

public import Energy.Averages
public import Energy.Rapid

@[expose] public section

/-! Intermediate estimates for the rational rows. These properties
are proved in the development and closed in the main theorem file. -/

namespace Energy
open Filter Topology
noncomputable section

def oscill (n : ℕ) : ℝ := rowMean (n+1) (fun v => |rowDiff n v|)

/-- Adjacent levels of Tao, Proposition 1.14. -/
def Mixing : Prop := Rapid oscill

def pair (n : ℕ) (v : ℕ) : ℝ := rho n v * rho (n+1) (3*v+1)

/-- Uniform higher moment of the positive mixed product.
The proof from adjacent mixing is in Energy.Moment.Upgrade. -/
def PairMoment : Prop := ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, 0 ≤ B ∧
  ∀ n, rowMean n (fun v => pair n v ^ (1+δ)) ≤ B

def exceed (n : ℕ) (t : ℝ) : ℝ :=
  rowMean n (fun v => if t < rho n v then 1 else 0)

/-- Cylinder form of the critical Haar tail of Weaver, eq. (25).
The cutoff comes first. At each cutoff the row may have to be arbitrarily deep. -/
def CriticalTail (κ : ℝ) : Prop := 0 < κ ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
    |t^2 * exceed n t - κ| ≤ ε

def drift : ℝ := Real.log 3 - (4/3)*Real.log 2

def increment (n : ℕ) := collision (n+1) - collision n

lemma pair_nonneg (d v : ℕ) : 0 ≤ pair d v :=
  mul_nonneg (rho_nonneg _ _) (rho_nonneg _ _)

lemma pair_level (n : ℕ) : Level n (pair n) := by
  intro x
  rw [pair, pair, rho_periodic, mul_add, ← pow_succ', add_right_comm, rho_periodic]

theorem increment_pair (n : ℕ) : increment n = (2/3)*rowMean n (pair n) :=
  collision_step n

theorem increment_diff (n : ℕ) :
    increment n = rowMean (n+1) (fun x => rowDiff n x ^ 2) :=
  (collision_difference n.le_succ).symm

theorem increment_nonneg (n : ℕ) : 0 ≤ increment n := by
  rw [increment_diff]
  exact mean_nonneg _ fun _ => sq_nonneg _

theorem increment_pos (n : ℕ) : 0 < increment n := by
  rw [increment_pair, rowMean]
  apply mul_pos (by norm_num)
  apply div_pos _ (by positivity)
  apply Finset.sum_pos' (fun v _ => pair_nonneg n v)
  refine ⟨if n=0 then 0 else 1,?_,?_⟩
  · cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, Finset.mem_range]
      exact one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)
  simp only [pair]
  apply mul_pos
  · split
    · subst n; simp
    exact ternary_unit_pos _ (by decide)
  exact ternary_unit_pos _ (by omega)

theorem collision_strict : StrictMono collision :=
  strictMono_nat_of_lt_succ fun n => sub_pos.mp (increment_pos n)

theorem collision_one_le (n : ℕ) : 1 ≤ collision n :=
  collision_zero ▸ collision_strict.monotone (Nat.zero_le n)

lemma diff_bound (n v : ℕ) : |rowDiff n v| ≤ 2 * rho n v := by
  rw [rowDiff, abs_le]
  constructor <;> linarith [rho_child n v, rho_nonneg n v, rho_nonneg (n+1) v]

def defectCost (n : ℕ) :=
  (2/3)*rowMean (n+1) (fun v => |rowDiff n v * rowDiff (n+1) (3*v+1)|)

theorem cost_nonneg (n : ℕ) : 0 ≤ defectCost n :=
  mul_nonneg (by norm_num) (mean_nonneg _ fun _ => abs_nonneg _)

end
end Energy
