module

public import Collatz.MarkSpacing.LogForm

/-!
# Removing the starting threshold by a common integer dilation
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

lemma dilate {N : ℕ} {a b : ℤ} (hs : 0 < size a b) :
    N < size ((↑(N+1:ℕ):ℤ)*a) ((↑(N+1:ℕ):ℤ)*b) := by
  rw [scale_size]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hs)

theorem from_bls (ext : Collatz.Separation.External.BLS) :
    ∃ C : ℝ, 0 < C ∧ Bound C := by
  obtain ⟨N,hN⟩ := ext
  let k := N+1
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨(k:ℝ)^6,by positivity,?_⟩
  intro a b hs
  have hd : N < size ((k:ℤ)*a) ((k:ℤ)*b) := dilate hs
  have ht : (1:ℝ) ≤ size ((k:ℤ)*a) ((k:ℤ)*b) :=
    by exact_mod_cast (show 1 ≤ size ((k:ℤ)*a) ((k:ℤ)*b) by omega)
  have h := weaken ht (hN _ _ 0 hd)
  simp only [scale_size,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_zero,add_zero] at h
  rw [mul_assoc (k:ℝ),mul_assoc (k:ℝ),← mul_add,abs_mul,abs_of_pos
    (show (0:ℝ) < k by positivity)] at h
  convert h using 1
  ring

end

end Collatz.MarkSpacing
