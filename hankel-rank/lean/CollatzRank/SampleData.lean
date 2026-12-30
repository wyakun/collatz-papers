module

public import CollatzRank.Shortcut
public import Mathlib.Tactic.FieldSimp

/-! Irregular observations. The two clocks are elapsed time and odd inputs.
All inequalities are rational, including the affine intercept bound. -/

@[expose] public section
namespace CollatzRank

def oddCount (x : ℤ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if orbit x i % 2 = 0 then oddCount x i else oddCount x i + 1

theorem oddCount_mono (x : ℤ) : Monotone (oddCount x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [oddCount]
  split <;> omega

def slopeQ (t u : ℕ → ℕ) (i j : ℕ) : ℚ :=
  3^(u j-u i) / 2^(t j-t i)

theorem slopeQ_pos (t u : ℕ → ℕ) (i j : ℕ) : 0 < slopeQ t u i j := by
  unfold slopeQ
  positivity

theorem slopeQ_mul {t u : ℕ → ℕ} {i j l : ℕ}
    (ht : t i ≤ t j) (ht' : t j ≤ t l) (hu : u i ≤ u j) (hu' : u j ≤ u l) :
    slopeQ t u i j * slopeQ t u j l = slopeQ t u i l := by
  unfold slopeQ
  rw [div_mul_div_comm, ← pow_add, ← pow_add,
      show u j-u i+(u l-u j) = u l-u i by omega,
      show t j-t i+(t l-t j) = t l-t i by omega]

theorem shortcut_affine (x : ℤ) {i j : ℕ} (hij : i ≤ j) :
    let β := (orbit x j:ℚ) - slopeQ id (oddCount x) i j * orbit x i
    0 ≤ β ∧ β+1 ≤ (3/2:ℚ)^(oddCount x j-oddCount x i) := by
  induction j, hij using Nat.le_induction with
  | base => simp [slopeQ]
  | succ j hij ih =>
    dsimp only at ih ⊢
    have he := oddCount_mono x hij
    rw [← slopeQ_mul (t := id) (by exact hij : id i ≤ id j)
      (show id j ≤ id (j+1) from Nat.le_succ j) he (oddCount_mono x (Nat.le_succ j))]
    by_cases h : orbit x j % 2 = 0
    · have hstep : (2:ℚ) * orbit x (j+1) = orbit x j := by
        exact_mod_cast (show 2*orbit x (j+1) = orbit x j by rw [orbit, ite_eq_left h]; omega)
      have hodd : oddCount x (j+1) = oddCount x j := by rw [oddCount, ite_eq_left h]
      have ha : slopeQ id (oddCount x) j (j+1) = 1/2 := by simp [slopeQ, hodd]
      rw [ha,hodd]
      constructor <;> linarith
    · have hstep : (2:ℚ) * orbit x (j+1) = 3*orbit x j+1 := by
        exact_mod_cast (show 2*orbit x (j+1) = 3*orbit x j+1 by rw [orbit, ite_eq_right h]; omega)
      have hodd : oddCount x (j+1) = oddCount x j+1 := by rw [oddCount, ite_eq_right h]
      have ha : slopeQ id (oddCount x) j (j+1) = 3/2 := by simp [slopeQ, hodd]
      rw [ha,hodd,show oddCount x j+1-oddCount x i = oddCount x j-oddCount x i+1 by omega,
        pow_succ]
      constructor <;> linarith

theorem shortcut_window_growth {x : ℤ} (hx : 0 < x) {i j : ℕ} (hij : i ≤ j) :
    (orbit x j:ℚ)+1 ≤ (3/2:ℚ)^(oddCount x j-oddCount x i) * ((orbit x i:ℚ)+1) := by
  have ha : oddCount x j-oddCount x i ≤ j-i := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih => rw [oddCount]; split <;> omega
  have ht : slopeQ id (oddCount x) i j ≤ (3/2:ℚ)^(oddCount x j-oddCount x i) := by
    rw [slopeQ, div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) ha)
  have hi : (0:ℚ) < orbit x i := by exact_mod_cast orbit_pos hx i
  have hh := (shortcut_affine x hij).2
  linarith [mul_le_mul_of_nonneg_right ht hi.le]

/-- Cumulative form of the sampling conditions and the affine estimates. -/
structure Observations (X : ℕ → ℤ) (t u : ℕ → ℕ) (b N : ℕ) : Prop where
  stride : 1 ≤ b
  pos : ∀ i, 0 < X i
  gap : ∀ i j, i ≤ j → j ≤ N → t i + b*(j-i) ≤ t j
  odds : ∀ i j, i ≤ j → j ≤ N → u i ≤ u j ∧ u j-u i ≤ b*(j-i)
  error : ∀ i j, i ≤ j → j ≤ N →
    let β := (X j:ℚ) - slopeQ t u i j * X i
    0 ≤ β ∧ β + 1 ≤ (3/2:ℚ)^(b*(j-i))
  growth : ∀ i j, i ≤ j → j ≤ N →
    (X j:ℚ)+1 ≤ (3/2:ℚ)^(b*(j-i)) * ((X i:ℚ)+1)

theorem sample_observations {x : ℤ} (hx : 0 < x) {t : ℕ → ℕ} {b N : ℕ}
    (hb : 1 ≤ b) (ht : ∀ i < N, t i + b ≤ t (i+1))
    (ho : ∀ i < N, oddCount x (t (i+1)) - oddCount x (t i) ≤ b) :
    Observations (fun i => orbit x (t i)) t (fun i => oddCount x (t i)) b N := by
  have gap (i j : ℕ) (h : i ≤ j) (hj : j ≤ N) : t i + b*(j-i) ≤ t j := by
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j h ih =>
      have := ht j hj
      rw [show j+1-i = j-i+1 by omega, Nat.mul_add, Nat.mul_one]
      specialize ih (by omega)
      omega
  have odds (i j : ℕ) (h : i ≤ j) (hj : j ≤ N) :
      oddCount x (t i) ≤ oddCount x (t j) ∧
        oddCount x (t j)-oddCount x (t i) ≤ b*(j-i) := by
    refine ⟨oddCount_mono x (by have := gap i j h hj; omega), ?_⟩
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j h ih =>
      have := ho j hj
      rw [show j+1-i = j-i+1 by omega, Nat.mul_add, Nat.mul_one]
      specialize ih (by omega)
      omega
  refine ⟨hb, fun _ => orbit_pos hx _, gap, odds, ?_, ?_⟩
  · intro i j h hj
    have he := shortcut_affine x (show t i ≤ t j by have := gap i j h hj; omega)
    exact ⟨he.1, he.2.trans (pow_le_pow_right₀ (by norm_num) (odds i j h hj).2)⟩
  · intro i j h hj
    have he := shortcut_window_growth hx (show t i ≤ t j by have := gap i j h hj; omega)
    have hi : (0:ℚ) < orbit x (t i) := by exact_mod_cast orbit_pos hx _
    exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (odds i j h hj).2) (by positivity))

end CollatzRank
