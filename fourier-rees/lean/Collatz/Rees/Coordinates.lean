module

public import Collatz.Rees.Circle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# The two coordinates on the unit circle

The unwrapped difference is positive for a nonempty list. An
explicit bound in terms of the number of ones is uniform in all
the gaps. The shifts of the raw residues are identical.
-/

@[expose] public section

namespace Collatz.Rees

lemma N_real (L : ℕ) : 0 < (N L : ℝ) := by exact_mod_cast N_pos L
lemma M_real (i : ℕ) : 0 < (M i : ℝ) := by exact_mod_cast M_pos i
lemma K_real (h p : ℕ) : 0 < (K h p : ℝ) := by exact_mod_cast K_pos h p

namespace Schedule

noncomputable section

variable (F : Schedule)

def X (s h p : ℕ) : ℝ := F.source s h p / ((N (F.E s) : ℝ) * N p)

def Y (s h p : ℕ) : ℝ := F.target s h p / ((M s : ℝ) * M h)

lemma X_eq (s h p : ℕ) :
    F.X s h p = (F.center s h p + F.n s / (N (F.E s) : ℝ)) / K h p := by
  have hn := N_real (F.E s)
  have hp := N_real p
  have hh := M_real h
  have e : (M h:ℝ) * F.source s h p = F.n s + (N (F.E s) : ℝ)*F.center s h p := by
    exact_mod_cast F.source_eq s h p
  rw [X,K,Nat.cast_mul]
  field_simp
  linarith only [e]

lemma Y_eq (s h p : ℕ) :
    F.Y s h p = (F.center s h p + F.u s / (M s : ℝ)) / K h p := by
  have hm := M_real s
  have hp := N_real p
  have hh := M_real h
  have e : (N p:ℝ) * F.target s h p = F.u s + (M s : ℝ)*F.center s h p := by
    exact_mod_cast F.target_eq s h p
  rw [Y,K,Nat.cast_mul]
  field_simp
  linarith only [e]

theorem X_shift (s h p : ℕ) :
    K h p * F.X s h p - F.Z s / (N (F.E s) : ℝ) = F.center s h p - (F.carry s:ℝ) := by
  have hn := N_real (F.E s)
  rw [F.X_eq,mul_div_cancel₀ _ (K_real h p).ne',F.Z_lift,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

theorem Y_shift (s h p : ℕ) :
    K h p * F.Y s h p - F.W s / (M s : ℝ) = F.center s h p - (F.carry s:ℝ) := by
  have hm := M_real s
  rw [F.Y_eq,mul_div_cancel₀ _ (K_real h p).ne',F.W_lift,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

theorem difference (s h p : ℕ) :
    F.Y s h p - F.X s h p = F.B s / ((N (F.E s) : ℝ)*M s*K h p) := by
  have hn := N_real (F.E s)
  have hm := M_real s
  have hk := K_real h p
  have e : (N (F.E s):ℝ) * F.u s = (M s:ℝ) * F.n s + F.B s := by
    exact_mod_cast F.canonical_pair s
  rw [F.Y_eq,F.X_eq]
  field_simp
  linarith only [e]

theorem compare {s : ℕ} (hs : 0 < s) (h p : ℕ) :
    0 < F.Y s h p - F.X s h p ∧
    F.Y s h p - F.X s h p < 1 / ((N s : ℝ)*K h p) := by
  have hn := N_real (F.E s)
  have hm := M_real s
  have hk := K_real h p
  have hr := N_real s
  have hb : 0 < (F.B s:ℝ) := by exact_mod_cast F.B_pos hs
  rw [F.difference]
  refine ⟨by positivity,?_⟩
  have e : (N s : ℝ) * F.B s < (M s:ℝ)*N (F.E s) := by exact_mod_cast F.B_small s
  field_simp
  linarith only [e]

end

end Schedule

end Collatz.Rees
