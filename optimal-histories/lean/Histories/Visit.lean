module

public import Histories.BitCount

/-! Uniform counts on simple orbit segments. Eight shortcut bits per block give a geometric tail without a logarithmic rounding step. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def low (n x m : ℕ) := (range n).filter fun i => U^[i] x < 2^m
def rate : ℝ := 6561/32

lemma mem_low {i : ℕ} : i ∈ low n x m ↔ i < n ∧ U^[i] x < 2^m := by simp [low]

lemma count_raw (hs : Simple n x) (m : ℕ) : (low n x m).card ≤ 2^m := by
  rw [← card_range (2^m)]
  apply card_le_card_of_injOn fun i => U^[i] x
  · exact fun _ h => mem_range.mpr (mem_low.mp h).2
  exact fun _ hi _ hj => hs (mem_low.mp hi).1 (mem_low.mp hj).1

lemma count_step (hx : x%2 = 1) (hs : Simple n x) (hm : 2*3^k ≤ 2^j) (m : ℕ) :
    ((low n x m).card:ℝ) ≤ (low n x j).card + (k:ℝ) + 3^m/2^k := by
  let p := fun i => dur k (U^[i] x) ≤ m
  let A := (low n x m).filter p
  let B := (low n x m).filter fun i => ¬p i
  let q := fun i => i + k < n
  have ha : A.card * 2^k ≤ 3^m := by
    apply high_card hx hs
    intro i hi
    obtain ⟨h,hp⟩ := mem_filter.mp hi
    exact ⟨(mem_low.mp h).1,(mem_low.mp h).2,hp⟩
  have hb : (B.filter q).card ≤ (low n x j).card := by
    apply card_le_card_of_injOn (fun i => i+k)
    · intro i hi
      obtain ⟨hi,hq⟩ := mem_filter.mp hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      apply mem_low.mpr
      refine ⟨hq,?_⟩
      rw [it_add]
      exact (low_image (odd_iter hx i) (mem_low.mp hi).2 (le_of_not_ge hp)).trans_le hm
    exact fun _ _ _ _ h => Nat.add_right_cancel h
  have hc : (B.filter (fun i => ¬q i)).card ≤ k := by
    conv_rhs => rw [← card_range k]
    apply card_le_card_of_injOn (fun i => i+k-n)
    · intro i hi
      have h := (mem_low.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
      apply mem_range.mpr
      change i+k-n < k
      have h' := (mem_filter.mp hi).2
      unfold q at h'
      omega
    intro i hi z hz he
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hz).2
    unfold q at h₁ h₂
    change i+k-n = z+k-n at he
    omega
  have he₁ : A.card + B.card = (low n x m).card := card_filter_add_card_filter_not p
  have he₂ := card_filter_add_card_filter_not (s := B) q
  have hb' : (B.card:ℝ) ≤ (low n x j).card + (k:ℝ) := by
    exact_mod_cast (show B.card ≤ (low n x j).card + k by omega)
  have ha' : (A.card:ℝ) ≤ 3^m/2^k := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast ha
  rw [← he₁,Nat.cast_add,add_comm]
  exact add_le_add hb' ha'

lemma clock_scale (j : ℕ) : 2*3^(5*j+4) ≤ 2^(8*(j+1)) := by
  rw [Nat.mul_succ,pow_add,pow_add,pow_mul,pow_mul]
  have h := Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) j
  norm_num at h ⊢
  omega

lemma clock_charge (j : ℕ) :
    (3:ℝ)^(8*(j+2)) / 2^(5*j+4) = (3^16/16) * rate^j := by
  rw [mul_add,pow_add,pow_add,pow_mul 3 8 j,pow_mul 2 5 j,rate,div_pow]
  norm_num
  ring

lemma rate_large (j : ℕ) : 5*(j:ℝ)+4 ≤ 5*rate^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ]
    unfold rate at *
    linarith [show (0:ℝ) ≤ j by positivity]

theorem visit_bound (hx : x%2 = 1) (hs : Simple n x) (j : ℕ) :
    ((low n x (8*j)).card:ℝ) ≤ 70*rate^j := by
  cases j with
  | zero =>
    norm_num
    exact_mod_cast (count_raw hs 0).trans (by norm_num : 2^0 ≤ 70)
  | succ j =>
    induction j with
    | zero =>
      have h : ((low n x 8).card:ℝ) ≤ 2^8 := by exact_mod_cast count_raw hs 8
      refine le_trans h ?_
      norm_num [rate]
    | succ j ih =>
      apply (count_step hx hs (clock_scale j) (8*(j+2))).trans
      rw [clock_charge,pow_succ rate (j+1),pow_succ rate j]
      have h := rate_large j
      push_cast
      rw [pow_succ] at ih
      unfold rate at *
      linarith only [ih,h,show (0:ℝ) ≤ (6561/32:ℝ)^j by positivity]

end
end Collatz.Histories
