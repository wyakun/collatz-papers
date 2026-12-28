module

public import Collatz.Basic.Parity
public import Collatz.Squares.Itinerary
public import Records.Period
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The actual odd clock, affine gain and energy. The only inverse histories here are paths of positive odd integers. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def dur (n x : ℕ) := (itinerary n x).sum
def gain (n x : ℕ) : ℝ := 3^n / (2:ℝ)^dur n x
def bias (n x : ℕ) : ℝ := U^[n] x - gain n x * x
def toll (x : ℕ) := log (1 + 1 / (3 * (x:ℝ)))
def cost (n x : ℕ) := ∑ i ∈ range n, toll (U^[i] x)

lemma nat_pos (hx : x%2 = 1) : 0 < x := by omega

lemma real_pos (hx : x%2 = 1) : 0 < (x:ℝ) := by exact_mod_cast nat_pos hx

lemma odd_iter (hx : x%2 = 1) (n : ℕ) : U^[n] x % 2 = 1 := by
  cases n with
  | zero => exact hx
  | succ n => rw [iterate_succ_apply']; exact odd_part _

lemma exp_pos' (hx : x%2 = 1) : 0 < exponent x := by
  have h := exponent_eq x
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, pow_zero, one_mul] at h
  have := odd_part x
  omega

lemma dur_add (n k x : ℕ) : dur (n+k) x = dur n x + dur k (U^[n] x) := by
  simp [dur, itinerary_append]

@[simp] lemma dur_zero (x : ℕ) : dur 0 x = 0 := rfl

lemma dur_succ (n x : ℕ) : dur (n+1) x = dur n x + exponent (U^[n] x) := by
  rw [dur_add]; simp [dur, itinerary]

lemma dur_ge (hx : x%2 = 1) (n : ℕ) : n ≤ dur n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dur_succ]
    have := exp_pos' (odd_iter hx n)
    omega

lemma gain_pos (n x : ℕ) : 0 < gain n x := by unfold gain; positivity

lemma gain_add (n k x : ℕ) : gain (n+k) x = gain n x * gain k (U^[n] x) := by
  rw [gain, dur_add, pow_add, pow_add, gain, gain]; ring

lemma gain_succ (n x : ℕ) : gain (n+1) x = gain n x * scale (exponent (U^[n] x)) := by
  rw [gain, dur_succ, pow_succ, pow_add, gain, scale]; ring

lemma orbit_affine (n x : ℕ) : (U^[n] x : ℝ) = gain n x * x + bias n x := by
  rw [bias]; ring

lemma bias_succ (n x : ℕ) : bias (n+1) x = up (exponent (U^[n] x)) (bias n x) := by
  let z := U^[n] x
  have h : (2:ℝ)^exponent z * U z = 3*z+1 := by exact_mod_cast exponent_eq z
  rw [bias, gain_succ, iterate_succ_apply', bias, up, scale]
  change (U z:ℝ) - gain n x * (3/2^exponent z) * x =
    (3*(z - gain n x * x)+1)/2^exponent z
  field_simp
  linarith only [h]

lemma actual (hx : x%2 = 1) (n : ℕ) :
    Path x (U^[n] x) n (gain n x) (bias n x) := by
  induction n with
  | zero => simpa [bias, gain] using Path.nil x hx
  | succ n ih =>
    rw [bias_succ, gain_succ, iterate_succ_apply']
    exact ih.snoc (odd_part _) (exp_pos' (odd_iter hx n)) (exponent_eq _)

lemma identify {g h : ℝ} (hp : Path x y n g h) :
    U^[n] x = y ∧ gain n x = g ∧ bias n x = h := by
  induction hp with
  | nil => simp [gain, bias]
  | @snoc z y n a g h _ hy _ e ih =>
    obtain ⟨hu, ha⟩ := step_values e hy
    rw [iterate_succ_apply', gain_succ, bias_succ, ih.1, ih.2.1, ih.2.2, hu, ha]
    exact ⟨rfl,rfl,rfl⟩

lemma toll_pos (hx : x%2 = 1) : 0 < toll x := by
  have := real_pos hx
  exact log_pos (lt_add_of_pos_right 1 (by positivity))

lemma toll_nn (x : ℕ) : 0 ≤ toll x :=
  log_nonneg (le_add_of_nonneg_right (by positivity))

lemma toll_le (x : ℕ) : toll x ≤ 1 / (3 * (x:ℝ)) := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1/(3*x) by positivity)
  simpa [toll] using h

lemma toll_anti (hx : 0 < x) (h : x ≤ y) : toll y ≤ toll x := by
  unfold toll
  apply log_le_log (by positivity)
  gcongr

lemma toll_log (hx : x%2 = 1) :
    toll x = log (U x) - log (3:ℝ) + exponent x * log 2 - log x := by
  have hx' := real_pos hx
  have hy := real_pos (odd_part x)
  have he : (2:ℝ)^exponent x * U x = 3*x+1 := by exact_mod_cast exponent_eq x
  rw [toll, show (1:ℝ) + 1/(3*x) = (2^exponent x * U x)/(3*x) by
    rw [he]; field_simp, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by norm_num) hx'.ne', log_pow]
  ring

@[simp] lemma cost_zero (x : ℕ) : cost 0 x = 0 := by simp [cost]

lemma cost_add (n k x : ℕ) : cost (n+k) x = cost n x + cost k (U^[n] x) := by
  rw [cost, sum_range_add, cost, cost]
  simp only [Nat.add_comm n _, iterate_add_apply]

lemma cost_succ (n x : ℕ) : cost (n+1) x = cost n x + toll (U^[n] x) :=
  sum_range_succ _ _

lemma cost_cons (n x : ℕ) : cost (n+1) x = toll x + cost n (U x) := by
  rw [Nat.add_comm, cost_add, cost_succ, cost_zero, zero_add, iterate_one, iterate_zero_apply]

lemma cost_nn (n x : ℕ) : 0 ≤ cost n x := sum_nonneg fun _ _ => toll_nn _

lemma cost_mono (x : ℕ) : Monotone fun n => cost n x :=
  monotone_nat_of_le_succ fun n => by
    simp only [cost_succ]; exact le_add_of_nonneg_right (toll_nn _)

theorem energy_clock (hx : x%2 = 1) (n : ℕ) :
    cost n x = log (U^[n] x) - log x + dur n x * log 2 - n * log 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cost_succ, ih, toll_log (odd_iter hx n), dur_succ, iterate_succ_apply']
    push_cast
    ring

theorem energy_gain (hx : x%2 = 1) (n : ℕ) :
    cost n x = log (U^[n] x) - log (gain n x * x) := by
  have := real_pos hx
  rw [energy_clock hx, log_mul (gain_pos _ _).ne' (by positivity), gain,
    log_div (by positivity) (by positivity), log_pow, log_pow]
  ring

/-- Equal odd parts of two dyadic representatives force a common exponent. -/
lemma dyadic_unique (hx : x%2 = 1) (hy : y%2 = 1)
    (he : (2:ℕ)^a * x = 2^b * y) : x = y ∧ a = b := by
  have bound : ∀ {p q u v : ℕ}, v%2 = 1 → 2^p*u = 2^q*v → p ≤ q := by
    intro p q u v hv h
    by_contra! hlt
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ p by omega)
    rw [pow_add, pow_succ, mul_assoc, mul_assoc] at h
    have := Nat.eq_of_mul_eq_mul_left (show 0 < 2^q by positivity) h
    omega
  have e := Nat.le_antisymm (bound hy he) (bound hx he.symm)
  subst b
  exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity) he, rfl⟩

lemma price_unique (hx : x%2 = 1) (hy : y%2 = 1)
    (he : gain n x * x = gain n y * y) : x = y := by
  rw [gain,gain] at he
  field_simp at he
  have hh : 2^dur n y*x = 2^dur n x*y := by rw [mul_comm _ x]; exact_mod_cast he
  exact (dyadic_unique hx hy hh).1

end
end Collatz.Histories
