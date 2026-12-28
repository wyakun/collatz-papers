module
public import Crossings.Finite.Observation

/-! The explicit family for sharpness of the four-term arity limit.
The first half consists of even steps. The second half repeats 011. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp

def half (n : ℕ) : ℕ := 3*n
def spanN (n : ℕ) : ℕ := 2*half n
def start (p n : ℕ) : ℕ := 2^(half n)*((2*p)^(half n)-10)
def lo (p n : ℕ) : ℝ := bits (step^[half n] (start p n))
def hi (p n : ℕ) : ℝ := bits (step^[spanN n] (start p n))
def left (p : ℕ) : ℝ := Real.log (2*p) / 2
def width : ℝ := gamma / 3 - 1/2
def right (p : ℕ) : ℝ := left p + width * Real.log 2

end Crossings.Sharp
