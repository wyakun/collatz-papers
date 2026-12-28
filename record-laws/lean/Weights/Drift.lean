module

public import Weights.High
public import Weights.Checks

/-! The certificate implies strict one-bit drift on every bounded interval. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates

/-- A drift inequality with uniform savings at bounded heights. -/
structure Barrier where
  F : ℕ → ℝ → ℝ
  K : ℝ
  hK : 0 < K
  nn : ∀ r x, 0 < x → 0 ≤ F r x
  upper : ∀ r x, pass r x → F r x ≤ K*x
  save : ∀ H : ℝ, 1 ≤ H → ∃ η : ℝ, 0 < η ∧ ∀ r x, pass r x →
    price theta * (F (child r true) ((3*x+1)/2) + F (child r false) (x/2)) +
      (if x ≤ H then η else 0) ≤ F r x

namespace Grid

variable {r : ℕ} {x H : ℝ} {d : Data}

lemma small_power (hx : 1/4 < x) : 1/4 ≤ x^p ∧ x^p ≤ 4*x := by
  have hz : 0 < x := by linarith
  rcases le_total 1 x with h|h
  · exact ⟨le_trans (by norm_num) (one_le_rpow h p_bias.1.le),
      (rpow_le_self_of_one_le h p_bias.2.le).trans (by linarith)⟩
  exact ⟨hx.le.trans (by
    simpa using rpow_le_rpow_of_exponent_ge hz h p_bias.2.le),
    (rpow_le_one hz.le h p_bias.1.le).trans (by linarith)⟩

lemma cost_even (d : Data) (r : ℕ) (hx : 0 < x) :
    price theta * cost d (child r false) (x/2) =
      x^p * ((1-Rates.slope)*U d (half r) (x/2)) := by
  rw [cost,show (x/2)^p = x^p * (2⁻¹:ℝ)^p by
    rw [div_eq_mul_inv,mul_rpow hx.le (by norm_num)],← tilt_false]
  change price theta * (x^p * (2⁻¹:ℝ)^p * U d (half r) (x/2)) = _
  ring

lemma cost_odd (d : Data) (r : ℕ) (hx : 0 < x) :
    price theta * cost d (child r true) ((3*x+1)/2) =
      x^p * (Rates.slope*bump x^p*U d (child r true) ((3*x+1)/2)) := by
  have hb := bump_pos hx
  have he : ((3*x+1)/2)^p = x^p * ((3:ℝ)/2)^p * bump x ^ p := by
    rw [← mul_rpow hx.le (by norm_num),← mul_rpow (by positivity) hb.le]
    congr 1
    unfold bump
    field_simp
  rw [cost,he,← tilt_true]
  ring

def saving (H : ℝ) := min (1/((den:ℝ)*val)) (1/(500*H))

lemma saving_pos (hH : 1 ≤ H) : 0 < saving H :=
  lt_min (one_div_pos.mpr (mul_pos den_pos val_pos)) (by positivity)

lemma one_step (hd : Valid d) (hH : 1 ≤ H) (ha : pass r x) :
    Rates.slope*bump x^p*U d (child r true) ((3*x+1)/2) +
      (if x ≤ H then saving H else 0) ≤ gate d r x := by
  rw [gate,ite_eq_left ha]
  rcases le_or_gt x 128 with hu|hu
  · apply le_trans _ (grid_cost hd (in_cell ha.floor hu) ha.2.1 hu)
    apply add_le_add_right
    split
    · exact min_le_left _ _
    · exact (saving_pos hH).le.trans (min_le_left _ _)
  apply le_trans _ (high_cost hd r hu)
  apply add_le_add_right
  split
  · rename_i hx
    exact (min_le_right _ _).trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  · exact one_div_nonneg.mpr (by linarith)

def barrier (hd : Valid d) : Barrier where
  F := cost d
  K := 4*(rho*3)
  hK := by have ht := slope_bias.1; unfold rho; positivity
  nn r x hx := mul_nonneg (by positivity) (U_bounds hd _ _).1
  upper r x ha := by
    have hx := ha.pos
    exact (mul_le_mul (small_power ha.floor).2 (U_bounds hd _ _).2
      (U_bounds hd _ _).1 (by positivity)).trans_eq (by ring)
  save H hH := by
    refine ⟨1/4*saving H,mul_pos (by norm_num) (saving_pos hH),?_⟩
    intro r x ha
    have hx := ha.pos
    have h := mul_le_mul_of_nonneg_left (one_step hd hH ha) (by positivity : 0 ≤ x^p)
    rw [mul_add,cost_odd d r hx,cost_even d r hx,cost,U_rec hd r x]
    have h₁ := mul_le_mul_of_nonneg_right (small_power ha.floor).1 (saving_pos hH).le
    by_cases hu : x ≤ H <;> simp only [hu,ite_true,ite_false] at h ⊢ <;> linarith only [h,h₁]

end Grid
theorem barrier_exists (c : Grid.Certificate) : Nonempty Barrier := by
  obtain ⟨_,hd⟩ := Grid.build_data c
  exact ⟨Grid.barrier hd⟩

end
end Collatz.Weights
