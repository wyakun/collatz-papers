module

public import Records.Weak

/-! Two summable tails give an arbitrarily small convolution at interior times. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

open Collatz.Bridge (decay_sum)
open scoped Topology

def remainder (L : ℕ) := ∑' j, db (j+L)

lemma remainder_nn (L : ℕ) : 0 ≤ remainder L := tsum_nonneg fun _ => (decay_pos _).le

lemma remainder_small {a : ℝ} (ha : 0 < a) : ∀ᶠ L : ℕ in atTop, remainder L < a :=
  (tendsto_sum_nat_add (f := Collatz.Bridge.decay)).eventually (gt_mem_nhds ha)

lemma after_bound (L : ℕ) (F : ℕ → ℝ) (s : Finset ℕ)
    (hf : Summable F) (hp : ∀ j, 0 ≤ F j) (hs : ∀ j ∈ s, L ≤ j) :
    ∑ j ∈ s, F j ≤ ∑' j, F (j+L) := by
  let t := s.image (fun j => j-L)
  apply le_trans _ (((summable_nat_add_iff L).mpr hf).sum_le_tsum t (fun i _ => hp _))
  unfold t
  rw [sum_image]
  · exact le_of_eq (sum_congr rfl fun i hi => by rw [Nat.sub_add_cancel (hs _ hi)])
  intro i hi j hj he
  have := hs i hi
  have := hs j hj
  change i-L=j-L at he
  omega

def interior (L S : ℕ) := (range (S+1)).filter fun j => L ≤ j ∧ L ≤ S-j

lemma central_sum (S L : ℕ) :
    ∑ j ∈ interior L S, db j * db (S-j) ≤ 16 * remainder L * db S := by
  let s := interior L S
  have hi (j) (hj : j ∈ s) := mem_range.mp (mem_filter.mp hj).1
  have h₁ : ∑ j ∈ s, db j ≤ remainder L :=
    after_bound L Collatz.Bridge.decay s decay_sum (fun _ => (decay_pos _).le)
      (fun _ h => (mem_filter.mp h).2.1)
  have h₂ : ∑ j ∈ s, db (S-j) ≤ remainder L := by
    let t := s.image fun j => S-j
    refine le_trans ?_ (after_bound L Collatz.Bridge.decay t decay_sum
      (fun _ => (decay_pos _).le) (by
        rintro _ h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hj).2.2))
    unfold t
    rw [sum_image]
    intro i hi' j hj hij
    change S-i=S-j at hij
    have := hi i hi'
    have := hi j hj
    omega
  apply le_trans (b := ∑ j ∈ s, (db j + db (S-j)) * (8*db S))
  · apply sum_le_sum
    intro j hj
    by_cases h : 2*j ≤ S
    · exact mul_le_mul (le_add_of_nonneg_right (decay_pos _).le) (decay_short h)
        (decay_pos _).le (add_pos (decay_pos _) (decay_pos _)).le
    have := hi j hj
    have hc := decay_short (by omega : 2*(S-j) ≤ S)
    rw [Nat.sub_sub_self (by omega)] at hc
    rw [mul_comm]
    exact mul_le_mul (le_add_of_nonneg_left (decay_pos _).le) hc (decay_pos _).le
      (add_pos (decay_pos _) (decay_pos _)).le
  rw [← sum_mul,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂)
    (mul_nonneg (by norm_num) (decay_pos _).le)).trans
  exact le_of_eq (by ring)

end Band

end
end Collatz.B2
