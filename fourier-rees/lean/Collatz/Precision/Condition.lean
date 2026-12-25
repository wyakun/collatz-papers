module

public import Collatz.Precision.Rees

/-!
# Conditional probabilities and the one-bit denominator
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {s h p a : ℕ} {v ε M' N' x y t : ℝ} {d : Law}

theorem restrict_bits (hk : Fits v s h p) (hp : 0 < p) :
    Fits v s h 1 := by
  have ht : K h 1 ≤ K h p := Nat.mul_le_mul_left _ (N_mono hp)
  exact (Nat.cast_le.mpr ht).trans hk

theorem initial_event (hs : 0 < s) (h a : ℕ) :
    Actual s h 1 a 1 = start s h a := by
  funext G
  have ht : U^[s] (G.initial s) ≡ 1 [MOD N 1] := end_is_odd hs G
  exact propext (and_iff_left ht)

theorem denominator (hm : 0 < M') (hu : t ≤ 1/2) (hy : |M'*y-1| ≤ t) :
    0 < y := by
  have ht := (abs_le.mp hy).1
  exact pos_of_mul_pos_right (show 0 < M'*y by linarith) hm.le

theorem relative_ratio (hm : 0 < M') (hn : 0 < N') (hu : t ≤ 1/2)
    (hy : |M'*y-1| ≤ t) (hx : |(M'*N'/2)*x-1| ≤ t) :
    |x/y - 2/N'| ≤ 4*t*(2/N') := by
  have ht : 0 ≤ t := (abs_nonneg _).trans hy
  have hy' := denominator hm hu hy
  have hh : 1/2 ≤ M'*y := by linarith [(abs_le.mp hy).1]
  have he : x/y - 2/N' = ((M'*N'/2*x-1) - (M'*y-1)) / (M'*y) * (2/N') := by
    field_simp
    ring
  rw [he,abs_mul,abs_div,abs_of_pos (mul_pos hm hy'),abs_of_pos (by positivity : 0 < 2/N')]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact (abs_sub _ _).trans ((add_le_add hx hy).trans (by nlinarith))

/-- Given joint estimates and an estimate for the start, sum the
conditional relative errors over any set of odd classes. -/
theorem conditional_sum (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s)
    (hu : t ≤ 1/2) (Y : Finset ℕ) (hY : Y ⊆ range (N p))
    (hy : |(M h:ℝ)*prob hs d (start s h a)-1| ≤ t)
    (hx : ∀ b ∈ Y, |((K h p:ℝ)/2)*prob hs d (Actual s h p a b)-1| ≤ t) :
    |prob hs d (fun G => start s h a G ∧ target s p Y G) / prob hs d (start s h a) -
      Y.card*(2/(N p:ℝ))| ≤ 4*t*(Y.card*(2/(N p:ℝ))) := by
  have hm : (0:ℝ) < M h := by exact_mod_cast M_pos h
  have hn : (0:ℝ) < N p := by exact_mod_cast N_pos p
  let f := fun b => prob hs d (Actual s h p a b) / prob hs d (start s h a)
  have ht (b : ℕ) (hb : b ∈ Y) : |f b - 2/N p| ≤ 4*t*(2/N p) := by
    have hd' := hx b hb
    rw [K,Nat.cast_mul] at hd'
    exact relative_ratio hm hn hu hy hd'
  rw [class_sum he hs hd hY,Finset.sum_div]
  have hr := (abs_sum_le_sum_abs (fun b => f b - 2/N p) Y).trans (sum_le_sum ht)
  rw [sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_left_comm (Y.card:ℝ)
    (4*t)] at hr
  exact hr

end

end Collatz.Precision
