module

public import Records.Shift
public import Records.StopSplit

/-! Parameters for the first-crossing induction. A common strict saving covers the two shifts of the endpoint and the requested depth. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
open Collatz.Bridge (decay decay_pos)
variable {a h R y b κ : ℝ} {M n : ℕ}

structure Gauge (a : ℝ) where
  R : ℝ
  L : ℝ
  M : ℕ
  δ : ℝ
  κ : ℝ
  hR : 0 ≤ R
  hL : 1 ≤ L
  hδ : Bias δ
  hκ : 0 < κ
  slack : exp (κ*(2*(R+1))) * δ < 1
  weak : ∀ h : ℝ, 0 ≤ h → ∀ n,
    ∑ j ∈ range (n+1), toll R a L h j * decay (n-j+M) ≤ δ * (L+h) * decay (n+M)
  free : ∀ h : ℝ, 0 ≤ h → ∀ n, ∑ j ∈ range (n+1), toll R a L h j ≤ δ * (L+h)

theorem gauge_exists (ha : 0 < a) : Nonempty (Gauge a) := by
  obtain ⟨r,hr,hu⟩ := choose_reset ha
  obtain ⟨C,hc,ht⟩ := toll_decay hr a
  obtain ⟨M,δ,hd,hw⟩ := shift_weight (gamma_bias r) hc
  let e := max δ (gamma r)
  have he : Bias e := ⟨hd.1.trans_le (le_max_left _ _),max_lt hd.2 (gamma_bias r).2⟩
  obtain ⟨κ,hκ,hk⟩ := right_choice (f := fun x => exp (x*(2*(r*slope+1))) * e)
    (b := 0) (by fun_prop) (by simpa using he.2)
  refine ⟨⟨r*slope,reserve r,M,e,κ,barrier_nn r,reserve_ge r,he,hκ,hk,?_,?_⟩⟩
  · intro h hh n
    have hl := zero_le_one.trans (reserve_ge r)
    have hp := add_nonneg hl hh
    exact (hw n _ _ hp (toll_nn hh hl) (contract hr hu hh n) (ht h hh)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) hp) (decay_pos _).le)
  intro h hh n
  exact (contract hr hu hh n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg (zero_le_one.trans (reserve_ge r)) hh))

lemma shift_back (n M : ℕ) : decay n ≤ rt M^3 * decay (n+M) := by
  apply decay_ratio
  have hs : rt (n+M)^2 ≤ (rt M * rt n)^2 := by
    rw [mul_pow,rt_sq,rt_sq,rt_sq,Nat.cast_add]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) M)]
  nlinarith [mul_pos (rt_pos M) (rt_pos n),rt_pos (n+M)]

lemma exp_linear (hk : 0 < κ) {z : ℝ} (hz : 0 ≤ z) :
    z + 2 ≤ (2+1/κ) * exp (κ*z) := by
  have he := add_one_le_exp (κ*z)
  have hu : z ≤ (1/κ)*exp (κ*z) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hk]
    linarith only [he]
  linarith only [he,hu,mul_nonneg hk.le hz]

def through (a h y b : ℝ) (x : Bits n) :=
  live a h x ∧ level x n = y ∧ ∃ i ≤ n, level x i ≤ -b

def baseCost (R κ : ℝ) (M : ℕ) :=
  constantB*(R+1)*(2+1/κ)*exp (κ*(2*R))*rt M^3

lemma base_pos (hr : 0 ≤ R) (hk : 0 < κ) (M : ℕ) : 0 < baseCost R κ M := by
  have := constantB_pos
  have hu := rt_pos M
  unfold baseCost
  positivity

lemma base_bound (hr : 0 ≤ R) (hk : 0 < κ) (n M : ℕ) :
    prob slope (fun x : Bits n => through a h y b x ∧ Above slope 1 R x) ≤
      baseCost R κ M * exp (κ*(y-b)) * decay (n+M) := by
  let F := fun x : Bits n => through a h y b x ∧ Above slope 1 R x
  have hc := constantB_pos
  have hd := decay_pos (n+M)
  by_cases hf : ∃ x, F x
  · obtain ⟨x,⟨_,hx,i,hi,he⟩,ha⟩ := hf
    have h₁ : 0 ≤ R+level x n := ha _ le_rfl
    have h₂ : 0 ≤ R+level x i := ha i hi
    rw [hx] at h₁
    have ht : R+y+2 ≤ (2+1/κ)* (exp (κ*(2*R))*exp (κ*(y-b))) := by
      apply (exp_linear hk h₁).trans
      rw [← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (show b ≤ R by linarith) hk.le]
    apply (unit_cost hr h₁ F (fun w hw =>
      ⟨hw.2,by rw [hw.1.2.1],by rw [hw.1.2.1]; linarith⟩)).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ constantB*(R+1)))
      (shift_back n M) (decay_pos n).le (by positivity)).trans
    exact le_of_eq (by unfold baseCost; ring)
  rw [prob_empty _ (fun w hw => hf ⟨w,hw⟩)]
  have := base_pos hr hk M
  positivity

end
end Collatz.B2
