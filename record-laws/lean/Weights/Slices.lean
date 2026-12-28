module

public import Weights.Geometric

/-! An exact sum over actual shortcut words, with arbitrary test function and prescribed duration. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Histories
open Bridge (decay decay_pos)
variable {n S : ℕ} {c : ℝ}

def dip (w : Bits S) : ℝ :=
  (range (S+1)).sup' (nonempty_range_iff.mpr (by omega)) fun i => -level w i

lemma dip_iff (w : Bits S) (b : ℝ) :
    b ≤ dip w ↔ ∃ i ≤ S, level w i ≤ -b := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (s := range (S+1))
    (nonempty_range_iff.mpr (by omega)) (fun i => -level w i)
  constructor
  · intro h
    rw [dip,he] at h
    exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),by linarith⟩
  rintro ⟨j,hj,hl⟩
  exact le_trans (by linarith : b ≤ -level w j)
    (le_sup' (fun i => -level w i) (mem_range.mpr (Nat.lt_succ_of_le hj)))

lemma dip_pos (w : Bits S) : 0 ≤ dip w :=
  (dip_iff _ _).mpr ⟨0,by omega,by simp [level]⟩

lemma dip_end (w : Bits S) : -level w S ≤ dip w :=
  (dip_iff _ _).mpr ⟨S,le_rfl,by simp⟩

def wordsAt (n S : ℕ) (c : ℝ) : Finset (Bits S) := univ.filter (actual n c)

lemma in_wordsAt {w : Bits S} : w ∈ wordsAt n S c ↔ actual n c w := by simp [wordsAt]

lemma sum_actual (hn : 0 < n) (hc : 0 ≤ c) (S : ℕ) (f : Bits S → ℝ) :
    ∑ x ∈ selected n c with dur n x = S, f (bits x S) = ∑ w ∈ wordsAt n S c, f w := by
  rw [duration_slice hn hc]
  refine sum_bij (fun x _ => bits x S) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ h => in_wordsAt.mpr (Energy.actual_bits hn h).1
  · intro X hx Y hy he
    have hh := Energy.first_rep hn hx he (Energy.actual_bits hn hy).2
    rwa [Nat.mod_eq_of_lt ((Energy.all_iff hn).mp hy).1,eq_comm] at hh
  intro w hw
  obtain ⟨x,hx⟩ := (parity_bijective (S+1)).surjective
    (Fin.append w (fun _ : Fin 1 => true))
  obtain ⟨he,ho⟩ := Energy.read_final (X := x.val) hx
  have ha := in_wordsAt.mp hw
  have hr := Starts.retained_at hn (show actual n c (bits x.val S) by rwa [he]) ho
  exact ⟨x.val,(Energy.all_iff hn).mpr ⟨x.isLt,hr⟩,he⟩

def times (n : ℕ) (c : ℝ) := (selected n c).image (dur n)

lemma in_times {S : ℕ} (h : S ∈ times n c) : n ≤ S := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact dur_ge (mem_labels.mp (mem_selected.mp hx).1).1.1 n

lemma sum_words (hn : 0 < n) (hc : 0 ≤ c) (f : ∀ S, Bits S → ℝ) :
    ∑ x ∈ selected n c, f (dur n x) (bits x (dur n x)) =
      ∑ S ∈ times n c, ∑ w ∈ wordsAt n S c, f S w := by
  rw [sum_by_image _ (dur n)]
  apply sum_congr rfl
  intro S _
  rw [← sum_actual hn hc]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

lemma prob_actual (q : ℝ) (n S : ℕ) (c : ℝ) :
    prob q (actual n c (S := S)) = ∑ w ∈ wordsAt n S c, wt q w := by
  rw [prob_sum,wordsAt,sum_filter]

lemma prob_plunged (n S : ℕ) (c b : ℝ) :
    prob slope (plunged n c b (S := S)) =
      ∑ w ∈ wordsAt n S c with b ≤ dip w, wt slope w := by
  rw [prob_sum,wordsAt,filter_filter,sum_filter]
  simp only [plunged,dip_iff]
  apply sum_congr rfl
  intro i _
  congr 1

lemma at_level {w : Bits S} (hw : w ∈ wordsAt n S c) : level w S = distance n S := by
  rw [level_last,(in_wordsAt.mp hw).1]
  rfl

lemma plunged_price (n S : ℕ) (c b t : ℝ) :
    ∑ _w ∈ wordsAt n S c with b ≤ dip _w,
        price theta ^ S * exp (t * max (distance n S) 0) =
      prob slope (plunged n c b (S := S)) *
        exp (t * max (distance n S) 0-P*distance n S) := by
  rw [prob_plunged,sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [tilt_bit,at_level (mem_filter.mp hw).1,mul_assoc,← exp_add,add_sub_cancel]

end
end Collatz.Weights
