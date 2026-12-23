module

public import Collatz.Bridge.Pairs
public import Collatz.Bridge.Marked

/-!
# The marked-step identity with Bernoulli weights
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Classical

noncomputable section

variable (D : Line)

lemma move_weight (p : ℝ) (y : Word × Word) :
    weight p (D.move y).1 * weight p (D.move y).2 = weight p y.1 * weight p y.2 := by
  rw [← weight_append,← weight_append]
  simp only [weight,List.count_append,List.length_append, D.move_length,D.move_count]

def markedSet (n : ℕ) (x : ℝ) :=
  (pairs n n).filter fun y => D.Marked y ∧ D.rise y.1 + D.rise y.2 = x

def twoSet (n : ℕ) (x : ℝ) :=
  (pairs n n).filter fun y => D.Two y ∧ D.rise y.1 + D.rise y.2 = x

lemma marked_mass (p : ℝ) (n : ℕ) (x : ℝ) :
    n * D.Q p n x = ∑ y ∈ D.markedSet n x, weight p y.1 * weight p y.2 := by
  rw [Q,law,sum_filter,← marked_sum,markedSet,sum_filter]
  apply sum_congr rfl
  intro y hy
  have hn := (mem_mark.mp hy).2
  simp only [rise_append,weight_append,Marked,and_iff_right hn]

variable {D} {n : ℕ} {x : ℝ} {y : Word × Word}

lemma move_mem (h : y ∈ D.markedSet n x) : D.move y ∈ D.twoSet n x := by
  obtain ⟨hy,hm,hx⟩ := mem_filter.mp h
  apply mem_filter.mpr
  refine ⟨mem_mark.mpr ⟨(D.move_length y).trans (mem_mark.mp hy).1,?_⟩,hm.two,
    (D.move_rise y).trans hx⟩
  intro he
  have hh := hm.two.1
  rw [he,rise_nil] at hh
  exact lt_irrefl _ hh

lemma undo_mem (h : y ∈ D.twoSet n x) : D.undo y ∈ D.markedSet n x := by
  obtain ⟨hy,hm,hx⟩ := mem_filter.mp h
  have hl := D.move_length (D.undo y)
  have hr := D.move_rise (D.undo y)
  rw [hm.right_inverse] at hl hr
  exact mem_filter.mpr ⟨mem_mark.mpr ⟨hl.symm.trans (mem_mark.mp hy).1,hm.marked.1⟩,
    hm.marked,hr.symm.trans hx⟩

theorem marked_identity (D : Line) (p : ℝ) (n : ℕ) (x : ℝ) :
    n * D.Q p n x = ∑ y ∈ D.twoSet n x, weight p y.1 * weight p y.2 := by
  rw [marked_mass]
  apply sum_nbij' D.move D.undo
  · exact fun _ => move_mem
  · exact fun _ => undo_mem
  · exact fun _ h => (mem_filter.mp h).2.1.left_inverse
  · exact fun _ h => (mem_filter.mp h).2.1.right_inverse
  · exact fun _ _ => (D.move_weight p _).symm

end

end Collatz.Bridge.Line
