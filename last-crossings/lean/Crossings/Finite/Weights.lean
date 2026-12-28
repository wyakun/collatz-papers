module
public import Crossings.Finite.Linear

/-! A weighted count for ordered tuples containing at most L exceptional entries. -/
@[expose] public section
noncomputable section
namespace Crossings.Finite
open Finset
open scoped Classical

/-- Give an exceptional entry weight δ and every other entry weight one.
The product of the weights of a qualifying tuple is at least δ^L. -/
theorem weighted_tuples {k L : ℕ} {D E : Finset ℕ} (sub : E ⊆ D)
    (P : (Fin k → ℕ) → Prop)
    (few : ∀ v ∈ tuples k D, P v → (univ.filter (fun i => v i ∈ E)).card ≤ L)
    {δ : ℝ} (pd : 0 < δ) (ud : δ ≤ 1) :
    δ^L * (((tuples k D).filter P).card : ℝ) ≤ ((D.card:ℝ) - E.card + δ*D.card)^k := by
  let w : ℕ → ℝ := fun j => if j ∈ E then δ else 1
  have nn (j : ℕ) : 0 ≤ w j := by unfold w; split <;> positivity
  have le : (E.card:ℝ) ≤ D.card := Nat.cast_le.mpr (card_le_card sub)
  have one : ∑ j ∈ D, w j ≤ (D.card:ℝ) - E.card + δ*D.card := by
    have h₁ : ∑ j ∈ D \ E, w j = (D.card:ℝ) - E.card := by
      calc
        _ = ∑ _j ∈ D \ E, (1:ℝ) := sum_congr rfl fun j hj =>
          ite_eq_right (mem_sdiff.mp hj).2
        _ = _ := by simp [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
    have h₂ : ∑ j ∈ E, w j = δ*E.card := by
      calc
        _ = ∑ _j ∈ E, δ := sum_congr rfl fun j hj => ite_eq_left hj
        _ = _ := by simp [mul_comm]
    rw [← sum_sdiff sub, h₁, h₂]
    exact add_le_add_right (mul_le_mul_of_nonneg_left le pd.le) _
  calc
    _ = ∑ _v ∈ (tuples k D).filter P, δ^L := by simp [mul_comm]
    _ ≤ ∑ v ∈ (tuples k D).filter P, ∏ i, w (v i) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨h,p⟩ := mem_filter.mp hv
      have e := prod_filter (s := univ) (fun i => v i ∈ E) (fun _ => δ)
      rw [prod_const] at e
      exact (pow_le_pow_of_le_one pd.le ud (few v h p)).trans_eq e
    _ ≤ ∑ v ∈ tuples k D, ∏ i, w (v i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun v _ _ => prod_nonneg fun i _ => nn _)
    _ = (∑ j ∈ D, w j)^k := by
      simpa only [tuples,prod_const,card_univ,Fintype.card_fin] using
        sum_prod_piFinset D (fun _ : Fin k => w)
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun j _ => nn _) one k

end Crossings.Finite
