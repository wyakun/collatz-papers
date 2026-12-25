module

public import Collatz.Precision.Sums
public import Mathlib.Data.Int.ModEq

/-!
# The two tests in Rees's questions and a width for all positive lengths
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {s p : ℕ} {v ε C A τ : ℝ} {d : Law}

def reesSum (s p : ℕ) (G : Schedule) : ℤ :=
  -(M s:ℤ) * ∑ i ∈ range s, (block (i+1) (G.L s i) p:ℤ)

def DigitTest (s p b : ℕ) (G : Schedule) :=
  reesSum s p G ≡ b [ZMOD N p]

theorem rees_residue (G : Schedule) (s p : ℕ) :
    reesSum s p G ≡ G.W s [ZMOD N p] := by
  apply Int.modEq_iff_dvd.mpr
  rw [reesSum,neg_mul,sub_neg_eq_add]
  exact_mod_cast (Nat.modEq_zero_iff_dvd.mp (G.digit_residue s p))

theorem rees_test (s p b : ℕ) : DigitTest s p b = Raw s 0 p 0 b := by
  funext G
  have h := rees_residue G s p
  simp only [DigitTest,Raw,show M 0 = 1 by rfl,Nat.modEq_one,true_and]
  rw [← Int.natCast_modEq_iff]
  exact propext ⟨h.symm.trans,h.trans⟩

lemma fits_binary (hps : (p:ℝ) ≤ v*s) : Fits v s 0 p := by
  rw [Fits,radius_eq,K,show M 0 = 1 by rfl,one_mul,N,Nat.cast_pow,Nat.cast_ofNat,
    ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by norm_num) hps

lemma prob_all (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s) :
    prob hs d (fun _ => True) = 1 := by
  have ht := (weight_sum he hs hd).tsum_eq
  simpa [prob,value,Sample.prob,Sample.mean_const] using ht

lemma make_small (ha : 0 < A) (ht : 0 < τ) (C : ℝ) :
    ∀ᶠ s : ℕ in atTop, C*loss A s ≤ τ := by
  have hl := (loss_zero ha).const_mul C
  rw [mul_zero] at hl
  exact (hl.eventually (Iio_mem_nhds ht)).mono (fun _ h => le_of_lt h)

/-- The test p ≥ 1 is empty for small lengths after reducing the
width. This removes the starting threshold also for the digit test. -/
theorem all_lengths (hv : 0 < v) {Q : ℕ → Prop} (ht : ∀ᶠ s : ℕ in atTop, Q s) :
    ∃ w : ℝ, 0 < w ∧ w ≤ v ∧ ∀ s p : ℕ, 0 < p → (p:ℝ) ≤ w*s → Q s := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ht
  let w := min v (1/((m:ℝ)+1))
  refine ⟨w,by unfold w; positivity,min_le_left _ _,?_⟩
  intro s p hp hps
  apply hm s
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
  have h₂ := (h₁.trans hps).trans
    (mul_le_mul_of_nonneg_right (min_le_right v (1/((m:ℝ)+1))) (Nat.cast_nonneg s))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₂
  exact_mod_cast (show (m:ℝ) ≤ s by linarith)

end

end Collatz.Precision
