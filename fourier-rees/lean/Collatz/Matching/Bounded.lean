module

public import Collatz.Matching.Merge
public import Collatz.Rees.Small

/-!
# The order bound for a mixed pair in either orientation
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

def detects (S a b : ℕ) (W : Word) (j : ℕ) :=
  (b ≠ 0 ∧ ¬(2:ℤ) ∣ deltaW (rank W j+1) (S-(j+1))) ∨
  (b = 0 ∧ a ≠ 0 ∧ ¬(3:ℤ) ∣ deltaZ (rank W j+1) (S-(j+1)))

def marked (S a b : ℕ) (W : Word) (j : ℕ) := Mixed W j ∧ detects S a b W j

variable {s S j R h p : ℕ} {i : Index} {W : Word}

lemma brief_forward (hi : i ∈ nonzero h p) (hb : Brief S s h p R i)
    (hw : W ∈ words s S) (hj : Free S j) (hm : Forward W j)
    (hd : detects S i.1 i.2 W j) :
    Away (raw s S h p i.1 i.2 (turn j W)-raw s S h p i.1 i.2 W) (1/(R+1:ℝ)) := by
  obtain ⟨r,hr,hr',he⟩ := hb
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_erase.mp hi).2
  have hs := forward_swap hw hj hm
  have hx : Whole (r * frequency ((schedule S W).E s) s h p i.1 i.2) := by
    rw [terminal hw]
    exact he
  intro k
  have hl : (r:ℝ) < (R:ℝ)+1 := by exact_mod_cast (Nat.lt_succ_of_le hr')
  refine (one_div_lt_one_div_of_lt (by exact_mod_cast hr : 0 < (r:ℝ)) hl).trans_le ?_
  apply hs.bounded_success (mem_range.mp ha) (mem_range.mp hb) hr hx _ k
  rw [moved_length hw hj hm]
  exact hd.imp_right And.right

lemma brief_success (hi : i ∈ nonzero h p) (hb : Brief S s h p R i)
    (hw : W ∈ words s S) (hj : Free S j) (hd : marked S i.1 i.2 W j) :
    Away (raw s S h p i.1 i.2 (turn j W)-raw s S h p i.1 i.2 W) (1/(R+1:ℝ)) := by
  rcases hd.1 with hm|hm
  · exact brief_forward hi hb hw hj hm hd.2
  have he := away_neg (brief_forward hi hb (kept hj hw) hj (reversed hm)
    (by unfold detects;rw [rank_same];exact hd.2))
  rw [turn_turn,neg_sub] at he
  exact he

theorem brief_match (hs : 0 < s) (ht : s ≤ S)
    (hi : i ∈ nonzero h p) (hb : Brief S s h p R i) (hr : 1 < R)
    {J : Finset ℕ} (hm : DisjointPairs S J) :
    amplitude hs ht h p i ≤ (sample hs ht).mean
      (fun W => Real.exp (-rate (1/(R+1:ℝ)) * hits J (marked S i.1 i.2 W))) := by
  have ht' : 1/(R+1:ℝ) < 1/2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (show 2 < R+1 by omega))
  apply (formulaRaw s S h p i.1 i.2).selected hs ht hm (by positivity) ht'
  exact fun _ hw j hj => brief_success hi hb hw (hm.1 j hj)

end

end Collatz.Matching
