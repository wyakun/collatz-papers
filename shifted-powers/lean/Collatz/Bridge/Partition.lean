module

public import Collatz.Bridge.Renewal
public import Collatz.Bridge.Fold

/-!
# Partition of the truncated product by two strict inequalities
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Classical Rates

noncomputable section

variable {D : Line} {a b : ℝ} {n j l : ℕ}

def cross (D : Line) (j l : ℕ) (a b : ℝ) :=
  ∑ u ∈ D.strip j a, D.Q D.q j u * D.flip.part (b-a+u) l

def lead (D : Line) (k j : ℕ) (a b : ℝ) :=
  ∑ u ∈ D.strip j a, D.Q D.q j u * D.flip.partialU k (b-a+u)

lemma partial_cross (D : Line) (k j : ℕ) (a b : ℝ) :
    D.lead k j a b = ∑ l ∈ range k, D.cross j l a b := by
  unfold lead cross partialU
  simp_rw [mul_sum]
  exact sum_comm

lemma cut_part (D : Line) (l : ℕ) {x b : ℝ} (hx : x ≤ b) :
    D.part x l = ∑ v ∈ D.strip l b, if v < x then D.Q D.q l v else 0 := by
  have hs : D.strip l x = (D.strip l b).filter (fun v => v < x) := by
    ext v
    simp only [mem_filter,mem_strip]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.trans_le hx⟩,h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
  rw [part,hs,sum_filter]

lemma cross_formula (D : Line) (j l : ℕ) (a b : ℝ) :
    D.cross j l a b =
    ∑ u ∈ D.strip j a, ∑ v ∈ D.flip.strip l b,
      if a-u < b-v then D.Q D.q j u * D.flip.Q D.q l v else 0 := by
  apply sum_congr rfl
  intro u hu
  have hh : b-a+u ≤ b := by linarith [(mem_strip.mp hu).2.2]
  rw [cut_part D.flip l hh,mul_sum]
  apply sum_congr rfl
  intro v _
  have he : v < b-a+u ↔ a-u < b-v := by constructor <;> intro h <;> linarith
  simp only [he,mul_ite,mul_zero]
  rfl

lemma cross_partition (hD : D.Regular) (hc : D.Compatible n (b-a)) (hn : j+l<n) :
    D.flip.cross j l a b + D.cross l j b a = D.flip.part a j * D.part b l := by
  rw [cross_formula,cross_formula,flip_twice,sum_comm (s := D.strip l b),
    ← sum_add_distrib,part,part,sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro v hv
  have h := no_tie hD.1.1 hc (mem_strip.mp hu).1 (mem_strip.mp hv).1 hn
  change (if a-u < b-v then D.flip.Q D.q j u * D.Q D.q l v else 0) +
    (if b-v < a-u then D.Q D.q l v * D.flip.Q D.q j u else 0) =
      D.flip.Q D.q j u * D.Q D.q l v
  rcases lt_or_gt_of_ne h with e|e
  · rw [ite_eq_right e.not_gt,ite_eq_left e,zero_add,mul_comm]
  · rw [ite_eq_left e,ite_eq_right e.not_gt,add_zero]

theorem product_partition (hD : D.Regular) (hc : D.Compatible n (b-a)) :
    (∑ j ∈ range (front n), D.flip.lead (rear n) j a b) +
    (∑ l ∈ range (rear n), D.lead (front n) l b a) =
      D.flip.partialU (front n) a * D.partialU (rear n) b := by
  simp_rw [partial_cross]
  rw [sum_comm (s := range (rear n)),← sum_add_distrib,partialU,partialU,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro l hl
  exact cross_partition hD hc (no_overlap (mem_range.mp hj) (mem_range.mp hl))

end

end Collatz.Bridge.Line
