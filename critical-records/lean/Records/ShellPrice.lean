module

public import Records.ShellSum

/-! Upper and lower prices of individual records on a shell, after multiplication by its relative width. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

lemma side_fraction (hj : j ≤ S) : portionSize j = side S j/(2*(N S:ℝ)) := by
  rw [← side_weight hj,window,blank_weight,N_add,Nat.cast_mul,mul_comm (N S:ℝ)]
  simp [N]

lemma term_bounds (hn : 0 < n) (hj : j ≤ n) (ht : 0 ≤ t) (h : X ∈ shell D n j t) :
    t/(4*inflation D*3^n) ≤ portionSize j*term n X ∧
    portionSize j*term n X ≤ inflation D/3^n := by
  obtain ⟨hs,⟨hx,hx'⟩,hr⟩ := (mem_shell hn).mp h
  have hl := side_real (time n X) j
  have hN := N_real (time n X)
  have hi := inflation_pos D
  have hu := band_ratio hs
  have he : (side (time n X) j:ℝ) ≤ X := Nat.cast_le.mpr hx
  have he' : (X:ℝ)+1 ≤ 2*side (time n X) j := by exact_mod_cast hx'
  have hX := hl.trans_le he
  have hg : t ≤ margin n X := (threshold (retained_mono hr ht)).mpr hr
  have hg' : margin n X ≤ 1 := (margin_le_third hn X).trans (by norm_num)
  have hp := log_bounds hX (margin_nn n X) hg'
  rw [side_fraction (hj.trans (time_ge hr.1 n))]
  constructor
  · have hh := (div_le_div₀ (margin_nn n X) hg (by positivity) he').trans hp.1
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity))
    apply le_trans (b := t/(4*(N (time n X):ℝ)))
    · exact div_le_div_of_nonneg_left ht (by positivity) (by linarith only [hu.1])
    exact le_of_eq (by field_simp; ring)
  apply le_trans (mul_le_mul_of_nonneg_left
    (hp.2.trans (div_le_div₀ zero_le_one hg' hl he)) (by positivity))
  apply le_trans (b := 1/(2*(N (time n X):ℝ))) (le_of_eq (by field_simp))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hu.2,show (0:ℝ) < inflation D * N (time n X) by positivity]

lemma lift_upper {P : Finset ℕ} {a : ℝ} (hn : 0 < n) (hj : j ≤ n)
    (hs : P ⊆ shell D n j 0) (hp : (P.card:ℝ) ≤ a * portionSize j * Band.size n) :
    ∑ X ∈ P, term n X ≤ a * inflation D * Band.densityScale n := by
  have hi := inflation_pos D
  apply (mul_le_mul_iff_right₀ (part_pos j)).mp
  rw [mul_sum]
  apply le_trans (sum_le_sum (fun X hx => (term_bounds hn hj le_rfl (hs hx)).2))
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
  exact le_of_eq (by unfold Band.densityScale; ring)

lemma lift_lower {P : Finset ℕ} {a : ℝ} (hn : 0 < n) (hj : j ≤ n)
    (ht : 0 ≤ t) (hs : P ⊆ shell D n j t)
    (hp : a * portionSize j * Band.size n ≤ P.card) :
    (a * t/(4*inflation D))*Band.densityScale n ≤ ∑ X ∈ P, term n X := by
  have hi := inflation_pos D
  apply (mul_le_mul_iff_right₀ (part_pos j)).mp
  rw [mul_sum]
  apply le_trans _ (sum_le_sum (fun X hx => (term_bounds hn hj ht (hs hx)).1))
  rw [sum_const,nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (by positivity))
  exact le_of_eq (by unfold Band.densityScale; ring)

end Energy

end
end Collatz.B2
