module

public import Collatz.Bridge.Pairs
public import Collatz.Bridge.Cut

/-!
# Exact finite decompositions at the minimum
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Classical

noncomputable section

variable (D : Line)

lemma at_minimum (n : ℕ) (f : Word → ℝ) :
    ∑ w ∈ bag n, f w =
      ∑ y ∈ pairs n (n+1) with D.Down y.1 ∧ D.Up y.2, f (y.1++y.2) := by
  apply sum_nbij' D.cut (fun y => y.1++y.2)
  · intro w hw
    have hs := D.cut_spec w
    refine mem_filter.mpr ⟨mem_all.mpr ?_,hs.2⟩
    rw [← List.length_append,← hs.1]
    exact mem_bag.mp hw
  · intro y hy
    rw [mem_bag,List.length_append]
    exact mem_all.mp (mem_filter.mp hy).1
  · exact fun w _ => (D.cut_spec w).1.symm
  · intro y hy
    obtain ⟨_,hd,hp⟩ := mem_filter.mp hy
    exact cut_append hd hp
  · intro w _
    exact congrArg f (D.cut_spec w).1

lemma flip_twice : D.flip.flip = D := by simp [flip]

lemma Q_flip (p : ℝ) (n : ℕ) (x : ℝ) :
    D.flip.Q p n x = law p n (fun w => D.Down w ∧ -D.rise w = x) := by
  rw [Q,law,law]
  symm
  apply sum_nbij' List.reverse List.reverse
  · intro w hw
    simp only [mem_filter,mem_bag,List.length_reverse,up_reverse,rise_flip] at hw ⊢
    exact hw
  · intro w hw
    simp only [mem_filter,mem_bag,List.length_reverse] at hw ⊢
    rw [← D.up_reverse,← D.rise_flip,List.reverse_reverse]
    exact hw
  · intros; simp
  · intros; simp
  · exact fun w _ => (weight_reverse p w).symm

lemma kernel_words (p : ℝ) (n : ℕ) (a b : ℝ) :
    D.kernel p n a b =
    ∑ y ∈ pairs n (n+1), if (D.Down y.1 ∧ D.Up y.2) ∧
      0 < a + D.rise y.1 ∧ a + D.rise y.1 + D.rise y.2 = b
      then weight p y.1 * weight p y.2 else 0 := by
  rw [kernel,law,sum_filter,at_minimum D,sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : D.Down y.1 ∧ D.Up y.2
  · have hs : D.Split (y.1++y.2) y.1 y.2 := ⟨rfl,h⟩
    simp only [h,ite_true,true_and,hs.stays,rise_append,weight_append,add_assoc]
  · simp [h]

end

end Collatz.Bridge.Line
