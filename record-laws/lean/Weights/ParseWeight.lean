module

public import Weights.Parsing

/-! A finite product estimate for the weighted collection of descriptions. -/

@[expose] public section

namespace Collatz.Weights
namespace Clock

open B2 Histories Function Finset Squares.Distances
open scoped Classical

noncomputable section

variable {x n b k m j s d t i a : ℕ}

variable {z y : ℝ}

def fee (z y : ℝ) (a : Mark) := z^a.1.sum * y^a.2
def total (z y : ℝ) (S : Finset Mark) := ∑ a ∈ S, fee z y a

lemma fee_nn (hz : 0 ≤ z) (hy : 0 ≤ y) (a : Mark) : 0 ≤ fee z y a := by
  unfold fee
  positivity

lemma total_nn (hz : 0 ≤ z) (hy : 0 ≤ y) (S : Finset Mark) : 0 ≤ total z y S :=
  sum_nonneg (fun i _ => fee_nn hz hy i)

lemma total_union (hz : 0 ≤ z) (hy : 0 ≤ y) (S T : Finset Mark) :
    total z y (S ∪ T) ≤ total z y S + total z y T := by
  have h := le_add_of_nonneg_right (a := total z y (S ∪ T)) (total_nn hz hy (S ∩ T))
  exact h.trans_eq sum_union_inter

lemma total_join (hz : 0 ≤ z) (hy : 0 ≤ y) (S T : Finset Mark) :
    total z y (join S T) ≤ total z y S * total z y T := by
  unfold total join
  refine (sum_image_le_of_nonneg (fun a _ => fee_nn hz hy a)).trans ?_
  rw [sum_product, sum_mul]
  apply le_of_eq
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [concat,fee,List.sum_append,pow_add]
  ring

def series (z : ℝ) := 1 + (1-z)⁻¹

lemma series_one (hl : z < 1) : 1 ≤ series z :=
  le_add_of_nonneg_right (inv_nonneg.mpr (by linarith))

lemma series_pos (hl : z < 1) : 0 < series z := zero_lt_one.trans_le (series_one hl)

lemma total_letters (hz : 0 ≤ z) (hl : z < 1) (hy : 0 ≤ y) (m : ℕ) :
    total z y (letters m) ≤ (1-z)⁻¹ := by
  unfold total letters
  refine (sum_image_le_of_nonneg (fun a _ => fee_nn hz hy a)).trans ?_
  simp only [fee,List.sum_singleton,pow_zero,mul_one]
  rw [← tsum_geometric_of_lt_one hz hl]
  exact (summable_geometric_of_lt_one hz hl).sum_le_tsum _ (fun _ _ => by positivity)

lemma total_short (hz : 0 ≤ z) (hl : z < 1) (hy : 0 ≤ y) (m k : ℕ) :
    total z y (short m k) ≤ series z ^ k := by
  induction k with
  | zero => simp [short,total,fee]
  | succ k ih =>
    rw [short]
    apply (total_union hz hy _ _).trans
    have hu := total_join hz hy (letters m) (short m k)
    have hv := mul_le_mul (total_letters hz hl hy m) ih (total_nn hz hy _)
      (inv_nonneg.mpr (by linarith))
    rw [pow_succ',show series z * series z ^ k = series z ^ k + (1-z)⁻¹ * series z ^ k by
      unfold series; ring]
    exact add_le_add (by simpa [total,fee] using one_le_pow₀ (series_one hl) (n := k)) (hu.trans hv)

def ratio (z y : ℝ) := z^9 + y*series z^9

lemma total_pieces (hz : 0 ≤ z) (hl : z < 1) (hy : 0 ≤ y) (m : ℕ) :
    total z y (pieces m) ≤ ratio z y := by
  rw [pieces,ratio]
  refine (total_union hz hy _ _).trans (add_le_add ?_ ?_)
  · simp [total,fee]
  refine (total_join hz hy _ _).trans ?_
  rw [show total z y {([],1)} = y by simp [total,fee]]
  exact mul_le_mul_of_nonneg_left (total_short hz hl hy m 9) hy

lemma total_library (hz : 0 ≤ z) (hl : z < 1) (hy : 0 ≤ y)
    (hr : ratio z y < 1) (m j : ℕ) :
    total z y (library m j) ≤ series z^8/(1-ratio z y) := by
  have hp := series_pos hl
  have hd : 0 < 1 - ratio z y := by linarith
  have h₀ : 0 ≤ ratio z y := by unfold ratio; positivity
  have he : series z^8 + ratio z y * (series z^8/(1-ratio z y)) =
      series z^8/(1-ratio z y) := by field_simp; ring
  induction j with
  | zero =>
    refine (total_short hz hl hy m 8).trans ?_
    exact (le_add_of_nonneg_right (by positivity)).trans_eq he
  | succ j ih =>
    rw [library]
    apply (total_union hz hy _ _).trans
    refine le_trans ?_ he.le
    exact add_le_add (total_short hz hl hy m 8) ((total_join hz hy _ _).trans
      (mul_le_mul (total_pieces hz hl hy m) ih (total_nn hz hy _) h₀))

def budget (z y : ℝ) := series z^9/(1-ratio z y)

theorem total_codes (hz : 0 ≤ z) (hl : z < 1) (hy : 0 ≤ y)
    (hr : ratio z y < 1) (m j : ℕ) : total z y (codes m j) ≤ budget z y := by
  have hp := series_pos hl
  rw [codes]
  apply (total_join hz hy _ _).trans
  have he : total z y (letters m) ≤ series z := (total_letters hz hl hy m).trans
    (le_add_of_nonneg_left zero_le_one)
  refine (mul_le_mul he (total_library hz hl hy hr m j) (total_nn hz hy _) hp.le).trans_eq ?_
  rw [← mul_div_assoc,← pow_succ',budget]

theorem small_ratio (hz : 0 < z) (hl : z < 1) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ ratio z y < 1 := by
  have hp : 0 < 1-z^9 := sub_pos.mpr (pow_lt_one₀ hz.le hl (by decide))
  have he := series_pos hl
  let y := (1-z^9)/(2*series z^9)
  have hy : 0 < y := by unfold y; positivity
  have hr : ratio z y < 1 := by
    have h : y*series z^9 = (1-z^9)/2 := by unfold y; field_simp
    rw [ratio,h]
    linarith
  refine ⟨y,hy,?_,hr⟩
  have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (series_one hl) (n := 9)) hy.le
  rw [ratio] at hr
  linarith only [hr,h,pow_pos hz 9]

end
end Clock
end Collatz.Weights
