module

public import Collatz.Conditioning.Prefix
public import Collatz.Moment.Penalty

/-!
# Any ordering of the observed positions and independent auxiliary randomness
-/

@[expose] public section

namespace Collatz.Conditioning

open Finset Rates Powers

noncomputable section

open Fourier

variable {n l u m : ℕ} {p η : ℝ}

lemma count_sum (w : Bits n) : count w = ∑ i, (w i).toNat := by
  rw [count,ones,sum_range]
  simp

def reorder (e : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) where
  toFun w i := w (e i)
  invFun w i := w (e.symm i)
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

lemma count_reorder (e : Equiv.Perm (Fin n)) (w : Bits n) :
    count (reorder e w) = count w := by
  rw [count_sum,count_sum]
  exact Equiv.sum_comp e (fun i => (w i).toNat)

lemma fixed_reorder (m : ℕ) (e : Equiv.Perm (Fin n)) (f : Bits n → ℝ) :
    fixed m (fun w => f (reorder e w)) = fixed m f := by
  unfold fixed
  congr 1
  exact Fintype.sum_equiv (reorder e) _ _ (fun w => by rw [count_reorder])

/-- Order the positions so the first l give precisely the observed ones.
The order and both tests may also depend on independent data i. -/
theorem comparison {I : Type*} (P : Sample I)
    (hp : Bias p) (hm : ((l+u:ℕ):ℝ)*p=m) (hm' : m ≤ l+u)
    (hη : 0 < η) (hη' : η ≤ 1) (hu : η*((l+u:ℕ):ℝ) ≤ u)
    (e : I → Equiv.Perm (Fin (l+u))) (f : I → Bits (l+u) → ℝ)
    (g : I → Bits l → ℝ) (hg : ∀ i ∈ P.labels, ∀ w, 0 ≤ g i w)
    (hf : ∀ i ∈ P.labels, ∀ (a : Bits l) (b : Bits u), count (Fin.append a b) = m →
      f i (reorder (e i) (Fin.append a b)) ≤ g i a) :
    P.mean (fun i => fixed m (f i)) ≤ (1/η)*P.mean (fun i => E p (g i)) := by
  rw [Moment.mul_mean]
  apply P.mean_mono
  intro i hi
  rw [← fixed_reorder m (e i)]
  exact prefix_fraction hp hm hm' hη hη' hu _ _ (hg i hi) (hf i hi)

end

end Collatz.Conditioning
