module

public import Collatz.Barrier.Crossing

/-!
# A bound uniform over starting heights and time scales
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

open Rates Powers

variable {p : ℝ} {A B z L r : ℝ} {m n t j : ℕ}

def scale (m : ℕ) (v : ℝ) := (1:ℝ)/m + |v|/Real.sqrt m

lemma half_length (hm : 2 ≤ m) (ht : m ≤ t) :
    Real.sqrt (m:ℝ) ≤ rt (2*t-2*(m/2)) ∧
    1 / Real.sqrt (↑(m/2:ℕ) : ℝ) ≤ 2 / Real.sqrt m := by
  have e : (m:ℝ) ≤ 4*((m/2:ℕ):ℝ) := by exact_mod_cast (show m ≤ 4*(m/2) by omega)
  have e' : (m:ℝ) ≤ ((2*t-2*(m/2):ℕ):ℝ) := by
    exact_mod_cast (show m ≤ 2*t-2*(m/2) by omega)
  refine ⟨Real.sqrt_le_sqrt (by linarith),?_⟩
  have hm' : 0 < m := by omega
  have hm'' : 0 < m/2 := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m/2)),
    Real.sqrt_nonneg (↑(m/2:ℕ) : ℝ)]

lemma scaled_bound (hm : 0 < m) (v : ℝ) {K V : ℝ} (hK : 0 ≤ K) (hV : 0 < V) :
    (1/V)/Real.sqrt m * (K*(2/Real.sqrt m+|v|)) ≤ 2*K/V*scale m v := by
  have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
  calc
    _ = K/V * (2*(1/(m:ℝ)) + |v|/Real.sqrt m) := by
      field_simp
      nlinarith only [congrArg (fun y : ℝ => K*y) hn]
    _ ≤ _ := by
      unfold scale
      rw [show 2*K/V = 2*(K/V) by ring]
      nlinarith only [mul_nonneg (div_nonneg hK hV.le)
        (div_nonneg (abs_nonneg v) (Real.sqrt_nonneg (m:ℝ)))]

theorem uniform_atom (hp : Bias p) (z : ℝ) (k : ℕ) (hm : 2 ≤ m) (ht : m ≤ t)
    (h : |A| ≤ L) (h' : |A+2*B| ≤ L) (hr : 0 < r) (hv : r ≤ B^2 * varBit p)
    {V : ℝ} (hV : 0 < V) (hV' : V ≤ varBit p) :
    prob p (crossing A B z t k (m := 2*t)) ≤
      2*(L*factor L r)/V * scale m (drift A B p) := by
  have hm' : 0 < m := by omega
  have hL := (abs_nonneg _).trans h
  have hf := zero_lt_one.trans_le (factor_ge hL hr)
  have hv' := varBit_pos hp
  have hw := rt_pos (2*t-2*(m/2))
  obtain ⟨h₁,h₂⟩ := half_length hm ht
  refine (first_crossing hp z k rfl (j := m/2) (by omega) (by omega) h h' hr hv).trans
    (le_trans ?_ (scaled_bound hm' _ (mul_nonneg hL hf.le) hV))
  gcongr

end

end Collatz.Barrier
