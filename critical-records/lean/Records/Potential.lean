module

public import Records.BridgeWeight
public import Records.CentralSum
public import Records.Truncate

/-! First moments of the discounted occupation sum and its control of the affine term. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {S j n L : ℕ} {R y t H : ℝ} {x : Bits S}

def pot (R t : ℝ) (s : Finset ℕ) (x : Bits S) :=
  ∑ j ∈ s, exp (-t*(R+level x j))

lemma pot_nn (R t : ℝ) (s : Finset ℕ) (x : Bits S) : 0 ≤ pot R t s x :=
  sum_nonneg fun _ _ => (exp_pos _).le

lemma pot_mono (R t : ℝ) {s u : Finset ℕ} (hs : s ⊆ u) (x : Bits S) :
    pot R t s x ≤ pot R t u x :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (exp_pos _).le

lemma interior_le {j : ℕ} (h : j ∈ interior L S) : j ≤ S :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)

lemma pot_cost (hR : 0 ≤ R) (hy : 0 ≤ R+y) (ht : 0 < t) (L S : ℕ) :
    E slope (fun x : Bits S => if pinned R y x then pot R t (interior L S) x else 0) ≤
      visitC t*(R+1)*(R+y+2)*(16 * remainder L * db S) := by
  let s := interior L S
  have eq (x : Bits S) :
      (if pinned R y x then pot R t (interior L S) x else 0) =
        ∑ j ∈ s, visitAt R y t j x := by
    by_cases hx : pinned R y x <;> simp [hx,visitAt,pot,s]
  rw [E_congr slope eq,E_sum slope s (fun j x => visitAt R y t j x)]
  have hc := visitC_pos ht
  apply le_trans _ (mul_le_mul_of_nonneg_left (central_sum S L) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun j hj => (bridge_visit hR hy ht (interior_le hj)).trans
    (le_of_eq (by ring))

def expensive (R y t H : ℝ) (L : ℕ) (x : Bits S) :=
  pinned R y x ∧ H < pot R t (interior L S) x

lemma markov (hR : 0 ≤ R) (hy : 0 ≤ R+y) (ht : 0 < t) (L S : ℕ) (H : ℝ) :
    H * prob slope (expensive R y t H L (S := S)) ≤
      visitC t*(R+1)*(R+y+2)*(16 * remainder L * db S) := by
  rw [prob,← E_mul]
  apply le_trans _ (pot_cost hR hy ht L S)
  apply E_mono slope_bias
  intro x
  by_cases h : expensive R y t H L x
  · rw [ite_eq_left h,ite_eq_left h.1,mul_one]
    exact h.2.le
  rw [ite_eq_right h,mul_zero]
  split
  · exact pot_nn _ _ _ _
  exact le_rfl

lemma flow_bound (hx : Above slope 1 R x) (ht : t ≤ log 3) :
    flow 0 x S ≤ gain x * exp (log 3*R) * pot R t (interior 0 S) x := by
  have hg := gain_pos x
  have hp : range S ⊆ interior 0 S := fun j h =>
    mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h; omega),Nat.zero_le _,Nat.zero_le _⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (pot_mono _ _ hp x) (by positivity))
  rw [flow_expansion x le_rfl,mul_zero,zero_add,pot,mul_sum]
  apply sum_le_sum
  intro j hj
  have hh : 0 ≤ R + level x j := hx j (mem_range.mp hj).le
  have he : -walk x j ≤ log 3 * R + -t*(R+level x j) := by
    rw [walk_eq]
    change -(level x j * log 3) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right ht hh]
  rw [term_log,mul_assoc (gain x) (exp _),← exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hg.le)
  exact mul_le_of_le_one_left (by positivity) (by linarith [(input_bounds x j).2])

lemma nonnegative_iff (n : ℕ) (x : Bits S) :
    nonnegativeEnd n x ↔ pinned 0 (n-S*slope) x := by
  unfold nonnegativeEnd pinned
  rw [level_last,sub_left_inj,Nat.cast_inj,and_comm]

end Band

end
end Collatz.B2
