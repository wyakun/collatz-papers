module

public import Collatz.Basic.Affine
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-! Sections 2, 6 and 8. Actual odd integer inverse steps, composition
of histories, and cancellation of a veto with the exact tie rule. -/

@[expose] public section

namespace Collatz.B2

noncomputable section

def scale (a : ℕ) := 3/(2:ℝ)^a
def up (a : ℕ) (m : ℝ) := (3*m+1)/(2:ℝ)^a

/-- Initial and terminal odd integers, gap count, gain and intercept. -/
inductive Path : ℕ → ℕ → ℕ → ℝ → ℝ → Prop
  | nil (x : ℕ) (hx : x%2=1) : Path x x 0 1 0
  | snoc {x z y k a : ℕ} {g m : ℝ} (h : Path x z k g m)
      (hy : y%2=1) (ha : 0 < a) (e : 2^a*y=3*z+1) :
      Path x y (k+1) (g*scale a) (up a m)

variable {x y z n k a : ℕ} {g m f b t : ℝ}

lemma scale_pos (a : ℕ) : 0 < scale a := by unfold scale; positivity

lemma up_mono (a : ℕ) : Monotone (up a) := by
  intro x y h
  unfold up
  gcongr

theorem Path.gain_pos (h : Path x y n g m) : 0 < g := by
  induction h with
  | nil => exact one_pos
  | snoc _ _ _ _ ih => exact mul_pos ih (scale_pos _)

lemma Path.start_odd (h : Path x y n g m) : x%2=1 := by induction h <;> assumption

lemma Path.end_odd (h : Path x y n g m) : y%2=1 := by cases h <;> assumption

theorem Path.affine (h : Path x y n g m) : (y:ℝ) = g*x+m := by
  induction h with
  | nil => ring
  | @snoc z y n a g m _ _ _ e ih =>
    have h₁ : (2:ℝ)^a * y = 3*z+1 := by exact_mod_cast e
    unfold up scale
    field_simp
    linear_combination h₁ + 3*ih

theorem Path.append (h : Path x z n g m) (q : Path z y k f b) :
    Path x y (n+k) (g*f) (m*f+b) := by
  induction q with
  | nil => simpa
  | @snoc z y k a f b _ hy ha e ih =>
    rw [← mul_assoc,show m*(f*scale a)+up a b = up a (m*f+b) by
      unfold scale up; ring]
    exact ih.snoc hy ha e

lemma Path.intercept (h : Path x y n g m) :
    0 ≤ m ∧ m ≤ (3/2:ℝ)^n-1 := by
  induction h with
  | nil => norm_num
  | @snoc z y k a g m _ _ ha _ ih =>
    have ht : (2:ℝ) ≤ 2^a := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ a by omega)
    have := ih.1
    unfold up
    refine ⟨by positivity,?_⟩
    apply (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<2) ht).trans
    rw [pow_succ]
    linarith only [ih.2]

/-- A shorter tie vetoes at t=0. Equal depth requires strict improvement. -/
def Veto (n : ℕ) (g m t : ℝ) (k : ℕ) (b : ℝ) :=
  (k < n ∧ (m ≤ b ∨ m-t*g < b)) ∨ (k = n ∧ m < b)

def Wins (y n : ℕ) (g m t : ℝ) :=
  ∀ ⦃z k : ℕ⦄ ⦃f b : ℝ⦄, Path z y k f b → ¬ Veto n g m t k b

theorem common_suffix {r : ℕ} {p c : ℝ} (hp : 0 < p) :
    Veto (n+r) (g*p) (m*p+c) t (k+r) (b*p+c) ↔ Veto n g m t k b := by
  rw [Veto,Veto,show m*p+c-t*(g*p) = (m-t*g)*p+c by ring]
  simp only [add_lt_add_iff_right, add_le_add_iff_right, mul_lt_mul_iff_left₀ hp,
    mul_le_mul_iff_left₀ hp,Nat.add_right_cancel_iff]

theorem Wins.prefix (q : Path z y k f b)
    (h : Wins y (n+k) (g*f) (m*f+b) t) : Wins z n g m t := by
  intro u r p c hx hv
  exact h (hx.append q) ((common_suffix q.gain_pos).mpr hv)

/-- Apply to the full veto after restoring any omitted initial part. -/
theorem no_early_meeting {u r : ℕ} {p c : ℝ} (win : Wins z n g m t)
    (rival : Path u z r p c) (tail : Path z y k f b) :
    ¬Veto (n+k) (g*f) (m*f+b) t (r+k) (c*f+b) :=
  fun hv => win rival ((common_suffix tail.gain_pos).mp hv)

/-- Deleting the first gap decreases the intercept by one third of
the gain of the longer word. -/
theorem Path.drop_first (h : Path x y (n+1) g m) :
    ∃ z f, Path z y n f (m-g/3) := by
  generalize he : n+1 = j at h
  induction h generalizing n with
  | nil => omega
  | @snoc z y k a p c prev hy ha e ih =>
    have hk : k = n := by omega
    subst k
    cases n with
    | zero =>
      cases prev
      refine ⟨y,1,?_⟩
      rw [show up a 0-1*scale a/3=0 by unfold up scale; ring]
      exact .nil _ hy
    | succ n =>
      obtain ⟨u,f,hf⟩ := ih rfl
      refine ⟨u,f*scale a,?_⟩
      rw [show up a c - p*scale a/3 = up a (c-p/3) by unfold up scale; ring]
      exact hf.snoc hy ha e

end
end Collatz.B2
