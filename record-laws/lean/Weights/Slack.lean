module

public import Weights.ParseWeight
public import Weights.Interfaces

/-! A summable joint weight on duration and distance to the duration bound. -/

@[expose] public section

namespace Collatz.Weights
namespace Clock

open B2 Histories Function Finset Squares.Distances
open scoped Classical

noncomputable section

variable {x n b k m j s d t i a : ℕ}

variable {z y : ℝ}

def slack (n x : ℕ) := 9*n - 4 * dur n x

def cost (z y : ℝ) (n x : ℕ) := z ^ dur n x * y ^ slack n x

lemma total_labels (hz : 0 ≤ z) (hl : z < 1) (hy : 0 ≤ y) (hu : y ≤ 1)
    (hr : ratio z y < 1) (n : ℕ) :
    ∑ x ∈ labels n, cost z y n x ≤ budget z y := by
  have hv : ∀ x ∈ labels n, ∃ d : ℕ, (itinerary n x,d) ∈ codes (3*n) n ∧
      4*dur n x+d < 9*n := fun x hx => parses (mem_labels.mp hx).1
  choose! d hd ht using hv
  let f := fun x => (itinerary n x,d x)
  have hi : Set.InjOn f ↑(labels n) := by
    intro u hu v hv he
    have eq : itinerary n u = itinerary n v := congrArg Prod.fst he
    exact unique_record_class hu hv (same_word (mem_labels.mp hu).1.1 (mem_labels.mp hv).1.1 eq).2.2
  have hs : (labels n).image f ⊆ codes (3*n) n := image_subset_iff.mpr hd
  refine le_trans ?_ (total_codes hz hl hy hr (3*n) n)
  unfold total
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => fee_nn hz hy i))
  rw [sum_image hi]
  refine sum_le_sum fun x hx => ?_
  have hm := ht x hx
  show cost z y n x ≤ z ^ dur n x * y ^ d x
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy hu (by unfold slack; omega)) (pow_nonneg hz _)

lemma cost_nn (hz : 0 ≤ z) (hy : 0 ≤ y) (n x : ℕ) : 0 ≤ cost z y n x :=
  mul_nonneg (pow_nonneg hz _) (pow_nonneg hy _)

open Filter Real

theorem total_summable (hz : 0 < z) (hl : z < 1) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ Summable (fun n => ∑ x ∈ labels n, cost z y n x) := by
  obtain ⟨r,hzr,hr⟩ := exists_between hl
  have hp := hz.trans hzr
  obtain ⟨u,hu,hu',ht⟩ := small_ratio hp hr
  refine ⟨u,hu,hu',?_⟩
  have hq : z/r < 1 := (div_lt_one hp).mpr hzr
  have hq' := div_pos hz hp
  apply Summable.of_nonneg_of_le (fun n => sum_nonneg fun a _ => cost_nn hz.le hu.le _ _)
    _ ((summable_geometric_of_lt_one hq'.le hq).mul_right (budget r u))
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_labels hp.le hr hu.le hu'.le ht n)
    (pow_nonneg hq'.le n))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have hn : n ≤ dur n x := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (duration_bound (mem_labels.mp hx).1).2.1
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq'.le hq.le hn) (cost_nn hp.le hu.le n x)
  refine le_trans ?_ hh
  rw [cost,cost,← mul_assoc,← mul_pow,div_mul_cancel₀ _ hp.ne']

end
end Clock
end Collatz.Weights
