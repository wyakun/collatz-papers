module

public import Records.Least

/-! The computable leading coefficient and its comparison with the density in the band. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

def total (n S : ℕ) := ∑ X ∈ base n S, margin n X
def mean (n S : ℕ) := total n S/N (S+1)
def coefficient (D : ℝ) (n : ℕ) := ∑ S ∈ Band.slots D n, mean n S

lemma total_nn (n S : ℕ) : 0 ≤ total n S := sum_nonneg fun _ _ => margin_nn _ _

lemma total_lo (hn : 0 < n) (ht : 0 ≤ t) (S : ℕ) :
    t * Band.number n S t ≤ total n S := by
  rw [← least_count hn,← margin_filter hn ht,mul_comm,← nsmul_eq_mul,← sum_const]
  apply le_trans (sum_le_sum (fun X hx => (mem_filter.mp hx).2))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => margin_nn _ _

lemma total_hi (hn : 0 < n) (S : ℕ) :
    total n S ≤ Band.number n S 0 / 3 := by
  apply le_trans (sum_le_sum (fun X _ => margin_le_third hn X))
  rw [sum_const,nsmul_eq_mul,base,least_count hn]
  exact le_of_eq (by ring)

lemma coefficient_lo (hn : 0 < n) (ht : 0 ≤ t) (D : ℝ) :
    t * Band.density D n t ≤ coefficient D n := by
  rw [Band.density,mul_sum]
  apply sum_le_sum
  intro S _
  rw [mean,N,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (total_lo hn ht S) (by positivity)

lemma coefficient_hi (hn : 0 < n) (D : ℝ) :
    coefficient D n ≤ Band.density D n 0 / 3 := by
  rw [Band.density,Finset.sum_div]
  apply sum_le_sum
  intro S _
  rw [mean,N,Nat.cast_pow,Nat.cast_ofNat,div_right_comm _ _ (3:ℝ)]
  exact div_le_div_of_nonneg_right (total_hi hn S) (by positivity)

lemma coefficient_bounds (hn : 0 < n) (hu : 0 ≤ u)
    (hb : ∀ t ≤ u, Band.Bounds D c B t n) :
    (u*c)*Band.densityScale n ≤ coefficient D n ∧
    coefficient D n ≤ (B/3)*Band.densityScale n := by
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb u le_rfl).lo hu).trans (coefficient_lo hn hu D)
  rw [div_mul_eq_mul_div]
  exact (coefficient_hi hn D).trans (div_le_div_of_nonneg_right (hb _ hu).hi (by norm_num))

theorem coefficient_size :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D ≥ D₀, ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
      ∀ᶠ n in atTop, c*Band.densityScale n ≤ coefficient D n ∧
        coefficient D n ≤ B*Band.densityScale n := by
  obtain ⟨D₀,u,_,hd,hu,_,_,_,h⟩ := Band.band_mass
  refine ⟨D₀,hd,?_⟩
  intro D hD
  obtain ⟨c,B,hc,hB,hb⟩ := h D hD
  refine ⟨u*c,B/3,by positivity,by positivity,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with n h' hn
  exact coefficient_bounds hn hu.le h'

end Energy

end
end Collatz.B2
