module

public import Collatz.Barrier.Candidate

/-!
# Width of the candidate set and the drift restriction
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

variable {m t s k l : ℕ} {A B z L p w : ℝ}

namespace Candidate

variable (c : Candidate A B z L p w m t k)

include c

lemma strip :
    z - |B| * w < drift A B p*t ∧ drift A B p*t ≤ z+L+|B| * w := by
  have h : |B*((k:ℝ)-2*p*t)| ≤ |B| * w := by rw [abs_mul]; gcongr; exact c.typical
  unfold drift
  constructor <;> linarith only [c.above,c.over,(abs_le.mp h).1,(abs_le.mp h).2]

theorem count_span (c' : Candidate A B z L p w m t l) :
    |B| * |(k:ℝ)-l| ≤ L := by
  rw [← abs_mul,abs_le]
  constructor <;> linarith only [c.above,c.over,c'.above,c'.over]

theorem time_span (c' : Candidate A B z L p w m s l) :
    |(t:ℝ)-s| ≤ 2*m ∧ |drift A B p| * |(t:ℝ)-s| ≤ L+2*|B| * w := by
  have ht : (m:ℝ) ≤ t := by exact_mod_cast c.lo
  have ht' : (t:ℝ) ≤ 3*m := by exact_mod_cast c.hi
  have hs : (m:ℝ) ≤ s := by exact_mod_cast c'.lo
  have hs' : (s:ℝ) ≤ 3*m := by exact_mod_cast c'.hi
  constructor
  · rw [abs_le]
    constructor <;> linarith
  rw [← abs_mul,abs_le]
  constructor <;> linarith only [c.strip.1,c.strip.2,c'.strip.1,c'.strip.2]

theorem drift_lower (hz : 0 ≤ z) (hw : 0 ≤ w) :
    -(|B| * w) ≤ drift A B p*m := by
  by_cases h : drift A B p ≤ 0
  · have h' := mul_le_mul_of_nonpos_left (Nat.cast_le (α := ℝ) |>.mpr c.lo) h
    linarith only [c.strip.1,hz,h']
  exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg (le_of_not_ge h) (by positivity))

theorem total_span (c' : Candidate A B z L p w m s l) (hm : 0 < m) :
    scale m (drift A B p) * |(t:ℝ)-s| ≤ 2 + (L+2*|B| * w)/Real.sqrt m := by
  rw [scale,add_mul,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div]
  exact add_le_add ((div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr (c.time_span c').1)
    (div_le_div_of_nonneg_right (c.time_span c').2 (Real.sqrt_nonneg _))

end Candidate

end

end Collatz.Barrier
