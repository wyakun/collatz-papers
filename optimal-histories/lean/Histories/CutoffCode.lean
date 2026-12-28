module

public import Histories.Detector
public import Histories.Readout

/-! A pure integer comparison for the periodicity certificate, with no logarithm evaluation. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Squares.Distances

section

variable {n k j m a b x y z u r s t : ℕ}

def topProduct (n : ℕ) : ℕ := ∏ j ∈ range n, (3*(2*j+1)+1)
def baseProduct (n : ℕ) : ℕ := ∏ j ∈ range n, (3*(2*j+1))

def certificate (n : ℕ) (q : ℕ → ℕ) (y : ℕ) : Bool :=
  decide (topProduct n * q y < y * (baseProduct n * 2^(3*n)))

lemma baseProduct_pos (n : ℕ) : 0 < baseProduct n :=
  Finset.prod_pos fun _ _ => by positivity

lemma cutoff_eq (n : ℕ) : cutoffProduct n = (topProduct n:ℝ) / baseProduct n := by
  rw [topProduct,baseProduct,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib,cutoffProduct]
  apply prod_congr rfl
  intro j _
  push_cast
  field_simp

theorem certificate_iff (hy : y%2=1) (n : ℕ) :
    certificate n (row n) y = true ↔ Detected n y := by
  rw [certificate,decide_eq_true_eq,← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [row_exact hy,Detected,cutoff_eq]
  have hb : (0:ℝ) < baseProduct n := by exact_mod_cast baseProduct_pos n
  rw [div_mul_eq_mul_div,div_lt_iff₀ hb]
  rw [show (topProduct n:ℝ) * (2^(3*n) * ((y:ℝ)-table n y)) =
      (topProduct n * ((y:ℝ)-table n y))*2^(3*n) by ring,
    ← mul_assoc (y:ℝ),mul_lt_mul_iff_left₀ (by positivity)]

theorem certificate_sound (hy : y%2=1) (h : certificate n (row n) y = true) :
    y ∈ periodicPts U :=
  detected_sound hy ((certificate_iff hy n).mp h)

theorem certificate_complete (hx : x%2=1) :
    ∀ᶠ n in atTop, certificate n (row n) (U^[n] x) = true ↔ Cyclic x := by
  filter_upwards [test_correct hx] with n h
  rw [certificate_iff (odd_iter hx n),h]

end
end Collatz.Histories
