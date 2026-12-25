module

public import Collatz.Matching.LeftRight

/-!
# A successful enlarged exchange cancels a raw character
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

def raw (s S h p a b : ℕ) (W : Word) := (schedule S W).phase s h p a b

def increment (s S h p a b i j : ℕ) : ℝ :=
  a * ((N j:ℝ) * deltaZ (i+1) (S-(j+1))) / M h +
    b * ((M (s-(i+1)):ℝ) * deltaW (i+1) (S-(j+1))) / N p

theorem formulaRaw (s S h p a b : ℕ) :
    Formula s S (raw s S h p a b) (increment s S h p a b) := by
  intro W hw j hj hm
  have e := forward_swap hw hj hm
  have hz := congrArg (fun v : ℤ => (v:ℝ)) e.change_Z
  have hw' := congrArg (fun v : ℤ => (v:ℝ)) e.change_W
  rw [(rank_mem hw hm.1).2,moved_length hw hj hm] at hz
  rw [moved_length hw hj hm] at hw'
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul] at hz hw'
  refine ⟨0,?_⟩
  rw [increment,← hz,← hw',Int.cast_zero]
  unfold raw Schedule.phase
  ring

variable {W : Word} {s S j h p a b : ℕ} {δ : ℝ} {r d : ℤ}

lemma raw_forward (hw : W ∈ words s S) (hj : Free S j) (hm : Forward W j)
    (hr : 0 < r)
    (ht : ∃ z : ℤ, (r:ℝ)*frequency S s h p a b = (d:ℝ)/K h p + z)
    (hd : |(d:ℝ)/K h p| ≤ δ) (hh : Away (right S h p d (rank W j) j) δ) :
    Away (raw s S h p a b (turn j W)-raw s S h p a b W) (δ/(2*r)) := by
  have e := forward_swap hw hj hm
  apply e.success h p a b hr (by rw [terminal hw];exact ht) hd
  obtain ⟨q,hq,_⟩ := e.phases h p
  rw [moved_length hw hj hm] at hq
  have he := away_add hh (d*q)
  rw [Int.cast_mul,right,← mul_add,← hq] at he
  exact he

theorem raw_success (hw : W ∈ words s S) (hj : Free S j)
    (hr : 0 < r)
    (ht : ∃ z : ℤ, (r:ℝ)*frequency S s h p a b = (d:ℝ)/K h p + z)
    (hd : |(d:ℝ)/K h p| ≤ δ) (hh : success (right S h p d) δ W j) :
    Away (raw s S h p a b (turn j W)-raw s S h p a b W) (δ/(2*r)) := by
  rcases hh.1 with hm|hm
  · exact raw_forward hw hj hm hr ht hd hh.2
  have he := away_neg (raw_forward (kept hj hw) hj (reversed hm) hr ht hd
    (by rw [rank_same];exact hh.2))
  rw [turn_turn,neg_sub] at he
  exact he

end

end Collatz.Matching
