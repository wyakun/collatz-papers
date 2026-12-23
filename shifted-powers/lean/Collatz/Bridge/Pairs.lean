module

public import Collatz.Bridge.Law

/-!
# Ordered pairs of words of a given total length

The parameter r cuts off the length of the second word. Put r=n
for a nonempty first word and r=n+1 to allow both empty pieces.
-/

@[expose] public section

namespace Collatz.Bridge

open Finset Classical

noncomputable section

def pairs (n r : ℕ) : Finset (Word × Word) :=
  (range r).biUnion fun j => bag (n-j) ×ˢ bag j

variable {n r : ℕ} {x : Word × Word}

lemma mem_pairs (hr : r ≤ n+1) :
    x ∈ pairs n r ↔ x.1.length + x.2.length = n ∧ x.2.length < r := by
  rw [pairs,mem_biUnion]
  simp only [mem_range,mem_product,mem_bag]
  constructor
  · rintro ⟨j,hj,h₁,h₂⟩
    constructor <;> omega
  · intro h
    exact ⟨x.2.length,h.2,by omega,rfl⟩

lemma mem_mark :
    x ∈ pairs n n ↔ x.1.length + x.2.length = n ∧ x.1 ≠ [] := by
  rw [mem_pairs (by omega),← List.length_pos_iff]
  omega

lemma mem_all : x ∈ pairs n (n+1) ↔ x.1.length + x.2.length = n := by
  rw [mem_pairs le_rfl]
  omega

lemma pairs_sum (n r : ℕ) (f : Word × Word → ℝ) :
    ∑ x ∈ pairs n r, f x =
      ∑ j ∈ range r, ∑ v ∈ bag j, ∑ u ∈ bag (n-j), f (u,v) := by
  have hd : (range r : Set ℕ).PairwiseDisjoint (fun j => bag (n-j) ×ˢ bag j) := by
    intro i _ j _ he
    apply disjoint_left.mpr
    intro y hi hj
    exact he ((mem_bag.mp (mem_product.mp hi).2).symm.trans
      (mem_bag.mp (mem_product.mp hj).2))
  rw [pairs,sum_biUnion hd]
  apply sum_congr rfl
  intro j _
  rw [sum_product,sum_comm]

lemma join_sum {j : ℕ} (hj : j ≤ n) (f : Word → ℝ) :
    ∑ v ∈ bag j, ∑ u ∈ bag (n-j), f (u++v) = ∑ w ∈ bag n, f w := by
  rw [sum_comm]
  have he : ∑ y ∈ bag (n-j) ×ˢ bag j, f (y.1++y.2) =
      ∑ u ∈ bag (n-j), ∑ v ∈ bag j, f (u++v) := sum_product _ _ _
  rw [← he]
  apply sum_bij (fun y _ => y.1++y.2)
  · intro y hy
    simp only [mem_product,mem_bag] at hy
    rw [mem_bag,List.length_append]
    omega
  · intro y hy z hz h
    simp only [mem_product,mem_bag] at hy hz
    obtain ⟨h₁,h₂⟩ := List.append_inj h (hy.1.trans hz.1.symm)
    exact Prod.ext h₁ h₂
  · intro w hw
    rw [mem_bag] at hw
    refine ⟨(w.take (n-j),w.drop (n-j)),?_,List.take_append_drop _ _⟩
    simp only [mem_product,mem_bag,List.length_take,List.length_drop,hw]
    omega
  · intros; rfl

lemma marked_sum (n : ℕ) (f : Word → ℝ) :
    ∑ x ∈ pairs n n, f (x.1++x.2) = n * ∑ w ∈ bag n, f w := by
  rw [pairs_sum]
  calc
    _ = ∑ _j ∈ range n, ∑ w ∈ bag n, f w :=
      sum_congr rfl fun _ hj => join_sum (mem_range.mp hj).le f
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

/-- Grouping by endpoint, with height values as a set of real numbers. -/
theorem by_height (D : Line) (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    ∑ w ∈ bag n with D.Up w, weight p w * f (D.rise w) =
      ∑ x ∈ D.levels n, D.Q p n x * f x := by
  unfold Line.Q law
  simp_rw [sum_mul]
  simp only [sum_filter]
  rw [sum_comm (s := D.levels n) (t := bag n)]
  apply sum_congr rfl
  intro w hw
  have hi : D.rise w ∈ D.levels n := mem_image_of_mem _ hw
  rw [sum_eq_single_of_mem (D.rise w) hi]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]

end

end Collatz.Bridge
