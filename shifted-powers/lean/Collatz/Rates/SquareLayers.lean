module

public import Collatz.Rates.Suffix
public import Collatz.Rates.Geometric

/-!
# Long suffixes for squares

The first omitted layer has twice its index at least the target count.
Every retained suffix has length comparable to the observation time.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {t k p : ℕ} {C : ℝ}

lemma large_square (ht : 24 ≤ t) : bar t + zeros 2 ≤ t := by
  rw [zeros_two]
  have ht' : (24:ℝ) ≤ t := by exact_mod_cast ht
  have h : (bar t:ℝ) + 3 ≤ t := by
    nlinarith [bar_le t,slope_bounds.2]
  exact_mod_cast h

lemma long_square (ht : 24 ≤ t) (hk : k < stop 2 t) :
    rt t ≤ 3 * rt (free 2 k t) := by
  have hh := (stop_iff (show 0 < 2 by decide)).mp hk
  have he := (fitted (by decide : 0 < 2) (large_square ht) hk).1
  rw [zeros_two] at he
  have he' := congrArg (fun i : ℕ => (i:ℝ)) he
  have hh' : (2:ℝ)*k < bar t := by exact_mod_cast hh
  have ht' : (24:ℝ) ≤ t := by exact_mod_cast ht
  push_cast at he'
  have h : (t:ℝ)+1 ≤ 9*((free 2 k t:ℝ)+1) := by
    nlinarith [bar_le t,slope_bounds.2]
  nlinarith only [h,rt_pos (free 2 k t),rt_sq t,rt_sq (free 2 k t)]

lemma square_tail_time (t : ℕ) (hp : p ≤ 3) : rt t ^ p ≤ 16 * poly (stop 2 t) := by
  have hk : bar t ≤ 2*stop 2 t := (cutoff_iff (by decide : 0 < 2)).mp le_rfl
  have hk' : (bar t:ℝ) ≤ 2*stop 2 t := by exact_mod_cast hk
  have ht : (t:ℝ)+1 ≤ 4*((stop 2 t:ℝ)+1) := by
    nlinarith [bar_gt t,slope_bounds.1,Nat.cast_nonneg (α := ℝ) t]
  calc
    _ ≤ rt t ^ 4 := pow_le_pow_right₀ (one_le_rt t) (by omega)
    _ = ((t:ℝ)+1)^2 := by rw [← rt_sq t]; ring
    _ ≤ (4*((stop 2 t:ℝ)+1))^2 := pow_le_pow_left₀ (by positivity) ht _
    _ = _ := by unfold poly; ring

def LocalBound (P : Bits t → Prop) (C : ℝ) (p : ℕ) : Prop :=
  ∀ k, k < stop 2 t → ∀ h, mass slope 2 k t h P * rt (free 2 k t)^p ≤ C * poly k * poly h

theorem local_endpoint (t : ℕ) : LocalBound (t := t) High (1 / varBit slope) 1 := by
  intro k _ h
  rw [pow_one]
  have hv := varBit_pos slope_bias
  refine (mul_le_mul_of_nonneg_right (mass_high tilt_slope 2 k h) (rt_pos _).le).trans
    ((atom_upper slope_bias _ _).trans ?_)
  exact le_trans (le_mul_of_one_le_right (by positivity) (poly_one k))
    (le_mul_of_one_le_right (mul_nonneg (by positivity) (poly_pos _).le) (poly_one h))

theorem local_survival (ht : 24 ≤ t) :
    LocalBound (t := t) Safe (288 / varBit slope^3) 3 := by
  intro k hk h
  have hf := (fitted (by decide : 0 < 2) (large_square ht) hk).1
  have hv := varBit_pos slope_bias
  refine (bridge_bound hf h).trans ?_
  have h0 := poly_pos k
  have h1 : ((2*k:ℕ):ℝ)+1 ≤ 2*poly k := by push_cast; linarith [poly_linear k]
  have h2 : (h:ℝ)+2 ≤ 2*poly h := by linarith [poly_linear h,Nat.cast_nonneg (α := ℝ) h]
  calc
    _ ≤ 72*(2*poly k)*(2*poly h)/varBit slope^3 := by gcongr
    _ = _ := by ring

lemma transfer_time {P : Bits t → Prop} (ht : 24 ≤ t) (hp : p ≤ 3)
    (hP : LocalBound P C p) (hk : k < stop 2 t) (h : ℕ) :
    mass slope 2 k t h P * rt t^p ≤ 27*C * poly k * poly h := by
  have h1 := long_square ht hk
  have h2 := rt_pos (free 2 k t)
  have ha : rt t ^ p ≤ 27 * rt (free 2 k t) ^ p := by
    apply (pow_le_pow_left₀ (rt_pos _).le h1 _).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) hp).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_left ha (mass_nonneg tilt_slope _ _ _ _ _)).trans
    (by linarith only [hP k hk h])

end Collatz.Rates
