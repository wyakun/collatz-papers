module

public import Energy.Increment.Clock

@[expose] public section

/-! Strict tails of the negative binomial count, their recurrence and
the comparison principle on the whole real line. -/

namespace Energy.Increment
open Height Edge Gaussian Real
noncomputable section

lemma upper_lipschitz : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
    |upper x - upper y| ≤ C * |x-y| := by
  obtain ⟨C,hC,h⟩ := pdf_decay.bound
  exact ⟨C,hC,fun x y => Gaussian.local_bound x y upper_deriv
    (fun z _ => by simpa only [abs_neg] using h z)⟩

def flag (y x : ℝ) : ℝ := if y < x then 1 else 0
lemma flag_bounds (y x : ℝ) : 0 ≤ flag y x ∧ flag y x ≤ 1 := by
  unfold flag; split <;> norm_num

lemma fits_unit {n : ℕ} {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) : Fits n f := by
  show Summable (fun j => nb n j * f j)
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (nb_nn _ _) (hf j).1)
    (fun j => mul_le_mul_of_nonneg_left (hf j).2 (nb_nn _ _)) (fits_one n)

def locValue (n j : ℕ) := (n:ℝ)*b - a*j
def kernel (n : ℕ) (x : ℝ) := expect n (fun j => flag x (locValue n j))

lemma kernel_bounds (n : ℕ) (x : ℝ) : 0 ≤ kernel n x ∧ kernel n x ≤ 1 := by
  have hh : Fits n (fun j => flag x (locValue n j)) := fits_unit (fun _ => flag_bounds _ _)
  exact ⟨tsum_nonneg fun j => mul_nonneg (nb_nn _ _) (flag_bounds _ _).1,
    (exp_le hh (fits_const n 1) (fun _ => (flag_bounds _ _).2)).trans_eq (exp_const _ _)⟩

lemma kernel_zero (x : ℝ) : kernel 0 x = flag x 0 := by
  simp [kernel,exp_zero,locValue]

lemma kernel_rec (n : ℕ) (x : ℝ) : op kernel n x = 0 := by
  let f := fun j => flag x (locValue (n+1) j)
  have hi (m : ℕ) : Fits m f := fits_unit fun j => flag_bounds _ _
  have hs : Fits (n+1) (fun j => f (j+1)) := fits_unit fun j => flag_bounds _ _
  have h := recursion (hi (n+1)) (hi n) hs
  have h1 : (fun j => f (j+1)) = fun j => flag (x+a) (locValue (n+1) j) := by
    funext j
    unfold f locValue flag
    push_cast
    split_ifs <;> first | rfl | linarith
  have h2 : f = fun j => flag (x-b) (locValue n j) := by
    funext j
    unfold f locValue flag
    push_cast
    split_ifs <;> first | rfl | linarith
  rw [h1,show expect n f = kernel n (x-b) by rw [h2];rfl] at h
  change 4 * expect (n+1) f - kernel (n+1) (x+a) - 3*kernel n (x-b) = 0
  rw [h]
  unfold kernel
  ring

lemma full_comparison {f : ℕ → ℝ → ℝ} (hf : ∀ n x, f n x ≤ 1)
    (h0 : ∀ x, f 0 x ≤ 0) (hop : ∀ n x, op f n x ≤ 0) :
    ∀ n x, f n x ≤ 0 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hb : BddAbove (Set.range (f (n+1))) := ⟨1,by
      rintro _ ⟨y,rfl⟩
      exact hf _ _⟩
    have ha (x : ℝ) : f (n+1) x ≤ (⨆ y, f (n+1) y) := le_ciSup hb _
    have hu : (⨆ y, f (n+1) y) ≤ (⨆ y, f (n+1) y)/4 := by
      apply ciSup_le
      intro x
      have hp := hop n x
      rw [op] at hp
      linarith [ha (x+a),ih (x-b)]
    intro x
    linarith [ha x]

end
end Energy.Increment
