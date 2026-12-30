module

public import Energy.Gaussian.Functions
public import Energy.Gaussian.Taylor

@[expose] public section

/-! Taylor bounds for the two translations in the recurrence. -/

namespace Energy.Gaussian
noncomputable section

theorem call_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ y d : ℝ,
    |psi (y+d) - (psi y - d*upper y + d^2/2*pdf y - d^3/6*hermite y)| ≤ C * |d|^4 := by
  obtain ⟨C,hC,h⟩ := h₁_decay.bound
  have h1 (x : ℝ) : HasDerivAt (fun t => -upper t) (pdf x) x := by
    simpa only [neg_neg,Pi.neg_def] using (upper_deriv x).neg
  have h2 (x : ℝ) : HasDerivAt (fun t => -hermite t) (-h₁ x) x := (hermite_deriv x).neg
  refine ⟨C,hC,fun y d => ?_⟩
  simpa only [mul_neg,← sub_eq_add_neg] using taylor_four psi_deriv h1 pdf_deriv h2 hC
    (fun x => by rw [abs_neg]; exact h x) y d

theorem pdf_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ y d : ℝ,
    |pdf (y+d) - (pdf y - d*hermite y)| ≤ C * |d|^2 := by
  obtain ⟨C,hC,h⟩ := h₁_decay.bound
  have h2 (x : ℝ) : HasDerivAt (fun t => -hermite t) (-h₁ x) x := (hermite_deriv x).neg
  refine ⟨C,hC,fun y d => ?_⟩
  simpa only [mul_neg,← sub_eq_add_neg] using taylor_two pdf_deriv h2 hC
    (fun x => by rw [abs_neg]; exact h x) y d

theorem bias_jet (A B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y d : ℝ,
    |bias A B (y+d) - (bias A B y + d*b₁ A B y + d^2/2*b₂ A B y)| ≤ C * |d|^3 := by
  obtain ⟨C,hC,h⟩ := (b₃_decay A B).bound
  exact ⟨C,hC,taylor_three (bias_deriv A B) (b₁_deriv A B) (b₂_deriv A B) hC h⟩

theorem slope_jet (A B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y d : ℝ,
    |(y+d)*b₁ A B (y+d) - y*b₁ A B y| ≤ C * |d| := by
  obtain ⟨C,hC,h⟩ := ((b₁_decay A B).add (b₂_decay A B).shift).bound
  have hd (x : ℝ) : HasDerivAt (fun z => z*b₁ A B z) (b₁ A B x + x*b₂ A B x) x := by
    apply ((hasDerivAt_id' x).mul (b₁_deriv A B x)).congr_deriv
    ring
  refine ⟨C,hC,fun y d => ?_⟩
  simpa only [add_sub_cancel_left] using local_bound (y+d) y hd (fun z _ => h z)

end
end Energy.Gaussian

/-! Cancellation at order three in inverse standard deviation. -/

namespace Energy.Gaussian
noncomputable section

def callChange (t y : ℝ) :=
  4*psi y - psi (y+3*t/2) - 3*stretch (y-t/2) (dilation (t^2))

def biasChange (A B t y : ℝ) :=
  4*bias A B y - bias A B (y+3*t/2) -
    3*bias A B (dilation (t^2)*(y-t/2))

lemma shift_abs {t : ℝ} (ht : 0 ≤ t) :
    |3*t/2| = 3*t/2 ∧ |-(t/2)| = t/2 :=
  ⟨abs_of_nonneg (by positivity),by rw [abs_neg,abs_of_nonneg (by positivity)]⟩

theorem call_change : ∃ C : ℝ, 0 ≤ C ∧ ∀ t y, 0 ≤ t → t^2 ≤ 1/2 →
    |callChange t y - 5/4*t^3*hermite y| ≤ C*t^4 := by
  obtain ⟨K,hK,h⟩ := call_jet
  obtain ⟨L,hL,hl⟩ := pdf_jet
  obtain ⟨M,hM,hm⟩ := scale_call
  refine ⟨6*K+L+3*M,by positivity,fun t y ht ht' => ?_⟩
  have hu := h y (3*t/2)
  have hv := h y (-(t/2))
  have hw := hl y (-(t/2))
  have hz := hm (y-t/2) (t^2) (sq_nonneg t) ht'
  rw [(shift_abs ht).1,abs_le] at hu
  rw [(shift_abs ht).2,← sub_eq_add_neg,abs_le] at hv hw
  rw [abs_le] at hz
  have hw1 := mul_le_mul_of_nonneg_left hw.1 (sq_nonneg t)
  have hw2 := mul_le_mul_of_nonneg_left hw.2 (sq_nonneg t)
  rw [callChange,abs_le]
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,hz.1,hz.2,hw1,hw2,
    show 0 ≤ K*t^4 by positivity,show 0 ≤ L*t^4 by positivity]

theorem bias_change (A B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t y, 0 ≤ t → t^2 ≤ 1/2 →
    |biasChange A B t y + 5*A/4*t^2*hermite y| ≤ C*t^3 := by
  obtain ⟨K,hK,h⟩ := bias_jet A B
  obtain ⟨L,hL,hl⟩ := slope_jet A B
  obtain ⟨M,hM,hm⟩ := scale_bias A B
  refine ⟨4*K+L+3*M,by positivity,fun t y ht ht' => ?_⟩
  have hu := h y (3*t/2)
  have hv := h y (-(t/2))
  have hw := hl y (-(t/2))
  have hz := hm (y-t/2) (t^2) (sq_nonneg t) ht'
  rw [(shift_abs ht).1,abs_le] at hu
  rw [(shift_abs ht).2,← sub_eq_add_neg,abs_le] at hv hw
  rw [abs_le] at hz
  have hw1 := mul_le_mul_of_nonneg_left hw.1 (sq_nonneg t)
  have hw2 := mul_le_mul_of_nonneg_left hw.2 (sq_nonneg t)
  have hi := congrArg (fun z => t^2*z) (show b₂ A B y = (5*A/6)*hermite y - y*b₁ A B y from rfl)
  have ht1 : t ≤ 1 := by nlinarith
  have hm' := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ M*t^3 by positivity)
  rw [biasChange,abs_le]
  constructor <;> linarith only [hi,hu.1,hu.2,hv.1,hv.2,hz.1,hz.2,hw1,hw2,hm',
    show 0 ≤ K*t^3 by positivity,show 0 ≤ L*t^3 by positivity]

theorem cancellation (A B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t y, 0 < t → t^2 ≤ 1/2 →
    |A/t * callChange t y + biasChange A B t y| ≤ C*t^3 := by
  obtain ⟨K,hK,h⟩ := call_change
  obtain ⟨L,hL,hl⟩ := bias_change A B
  refine ⟨|A| * K+L,by positivity,fun t y ht ht' => ?_⟩
  have he : A/t * callChange t y + biasChange A B t y =
      A/t * (callChange t y - 5/4*t^3*hermite y) +
        (biasChange A B t y + 5*A/4*t^2*hermite y) := by field_simp;ring
  rw [he,add_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (hl _ _ ht.le ht')
  rw [abs_mul,abs_div,abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_left (h _ _ ht.le ht') (by positivity : 0 ≤ |A|/t)).trans_eq
  field_simp

end
end Energy.Gaussian
