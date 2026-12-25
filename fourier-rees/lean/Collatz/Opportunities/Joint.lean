module

public import Collatz.Conditioning.Auxiliary
public import Collatz.Precision.Inputs
public import Collatz.Matching.Auxiliary
public import Collatz.Rees.Opportunity

/-!
# The independent free word and fair mask
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

variable {p : ℝ} {m n : ℕ}

theorem fair : Bias (1/2) := ⟨by norm_num,by norm_num⟩

def pair (p : ℝ) (f : Bits n → Bits n → ℝ) :=
  E p (fun w => E (1/2) (f w))

lemma pair_mono (hp : Bias p) {f g : Bits n → Bits n → ℝ}
    (h : ∀ w z, f w z ≤ g w z) : pair p f ≤ pair p g :=
  E_mono hp fun w => E_mono fair (h w)

lemma pair_congr (p : ℝ) {f g : Bits n → Bits n → ℝ}
    (h : ∀ w z, f w z = g w z) : pair p f = pair p g :=
  congrArg (pair p) (funext fun w => funext (h w))

lemma pair_free (p : ℝ) (f : Bits n → ℝ) :
    pair p (fun w _ => f w) = E p f := by simp only [pair,E_const]

lemma pair_const (p c : ℝ) : pair p (fun _ _ : Bits n => c) = c := by
  simp only [pair,E_const]

lemma pair_mul (p c : ℝ) (f : Bits n → Bits n → ℝ) :
    pair p (fun w z => c * f w z) = c * pair p f := by
  simp only [pair,E_mul]

lemma pair_add (p : ℝ) (f g : Bits n → Bits n → ℝ) :
    pair p (fun w z => f w z + g w z) = pair p f + pair p g := by
  simp only [pair,E_add]

lemma pair_sub (p : ℝ) (f g : Bits n → Bits n → ℝ) :
    pair p (fun w z => f w z - g w z) = pair p f - pair p g := by
  simp only [pair,E_sub]

lemma pair_sum {ι : Type} (p : ℝ) (s : Finset ι) (f : ι → Bits n → Bits n → ℝ) :
    pair p (fun w z => ∑ i ∈ s, f i w z) = ∑ i ∈ s, pair p (f i) := by
  simp only [pair,E_sum]

lemma swap (p q : ℝ) (f : Bits m → Bits n → ℝ) :
    E p (fun w => E q (f w)) = E q (fun z => E p (fun w => f w z)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_append (m n : ℕ) (p : ℝ) (f : Bits (m+n) → Bits (m+n) → ℝ) :
    pair p f = pair p (fun w z : Bits m => pair p (fun a b : Bits n =>
      f (Fin.append w a) (Fin.append z b))) := by
  unfold pair
  rw [E_append]
  apply E_congr
  intro w
  simp_rw [E_append m n (1/2)]
  exact swap _ _ _

theorem pair_cost (hp : Bias p) {f : Bits n → Bits n → ℝ}
    (hf : ∀ w z, 0 ≤ f w z) {w z : Bits n} (h : 1 ≤ f w z) :
    wt p w * wt (1/2) z ≤ pair p f := by
  have hn (a b : Bits n) := mul_nonneg (wt_pos fair b).le (hf a b)
  have hz : wt (1/2) z ≤ E (1/2) (f w) :=
    (le_mul_of_one_le_right (wt_pos fair z).le h).trans
      (single_le_sum (fun b _ => hn w b) (mem_univ z))
  exact (mul_le_mul_of_nonneg_left hz (wt_pos hp w).le).trans
    (single_le_sum (fun a _ => mul_nonneg (wt_pos hp a).le
      (sum_nonneg fun b _ => hn a b)) (mem_univ w))

end

end Collatz.Opportunities
