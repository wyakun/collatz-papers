module

public import Collatz.Conditioning.Atoms
public import Collatz.Rates.Blocks

/-!
# Conditioning a Bernoulli word at its total
-/

@[expose] public section

namespace Collatz.Conditioning

open Finset Rates Powers

noncomputable section

variable {p : ℝ} {n m : ℕ}

def fixed (m : ℕ) (f : Bits n → ℝ) :=
  (∑ w, if count w = m then f w else 0) / n.choose m

theorem conditional (p : ℝ) (hm : m ≤ n) (f : Bits n → ℝ) :
    atom p n m * fixed m f =
      E p (fun w => if count w = m then f w else 0) := by
  have hn : (n.choose m:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  rw [Bridge.atom_choose,fixed,E]
  have hh (z : ℝ) :
      (n.choose m:ℝ) * p^m * (1-p)^(n-m) * (z/n.choose m) =
        (p^m * (1-p)^(n-m))*z := by field_simp
  rw [hh,mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases hw : count w=m
  · simp [hw,wt]
  simp [hw]

lemma fixed_one (hm : m ≤ n) : fixed m (fun _ : Bits n => 1) = 1 := by
  have hp : Bias (1/2) := ⟨by norm_num,by norm_num⟩
  apply mul_left_cancel₀ (mean_pos hp hm).ne'
  rw [conditional (1/2) hm,mul_one]
  rw [atom,prob]
  apply E_congr
  intro w
  by_cases h : count w=m <;> simp [h]

lemma fixed_mono {f g : Bits n → ℝ} (h : ∀ w, count w = m → f w ≤ g w) :
    fixed m f ≤ fixed m g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro w _
  split
  · exact h w (by assumption)
  exact le_rfl

lemma E_nonneg (hp : Bias p) {f : Bits n → ℝ} (hf : ∀ w, 0 ≤ f w) : 0 ≤ E p f :=
  (E_const (n := n) p 0).symm.le.trans (E_mono hp hf)

end

end Collatz.Conditioning
