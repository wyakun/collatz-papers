module

public import Records.IntegerLaw

/-! A finite layer-cake inequality for signed coefficients. The proof subtracts the smallest positive height. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {s : Finset ℕ} {f a : ℕ → ℝ} {A B : ℝ}

theorem layers (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ A)
    (ht : ∀ t : ℝ, 0 < t → t ≤ A → |∑ x ∈ s.filter (fun x => t ≤ f x), a x| ≤ B) :
    |∑ x ∈ s, a x*f x| ≤ A * B := by
  generalize he : (s.filter (fun x => 0 < f x)).card = k
  induction k using Nat.strong_induction_on generalizing f A with
  | ind k ih =>
    let p := s.filter fun x => 0 < f x
    by_cases hp : p.Nonempty
    · obtain ⟨x,hx,hm⟩ := p.exists_min_image f hp
      obtain ⟨hs,hl⟩ := mem_filter.mp hx
      have hu := (hf x hs).2
      let g := fun y => max 0 (f y-f x)
      have hg (y) (hy : y ∈ s) : 0 ≤ g y ∧ g y ≤ A-f x :=
        ⟨le_max_left _ _,max_le (by linarith) (by linarith [(hf y hy).2])⟩
      have hc : (s.filter fun y => 0 < g y) ⊂ p := by
        constructor
        · intro y hy
          obtain ⟨hy,hy'⟩ := mem_filter.mp hy
          have : 0 < f y-f x := (lt_max_iff.mp hy').resolve_left (lt_irrefl _)
          exact mem_filter.mpr ⟨hy,by linarith⟩
        intro h
        have hh := (mem_filter.mp (h hx)).2
        simp [g] at hh
      have hq (t : ℝ) (h : 0 < t) (h' : t ≤ A-f x) :
          |∑ y ∈ s.filter (fun y => t ≤ g y), a y| ≤ B := by
        have hc : s.filter (fun y => t ≤ g y) =
            s.filter (fun y => t+f x ≤ f y) := by
          apply filter_congr
          intro y _
          rw [show g y = max 0 (f y-f x) from rfl,le_max_iff,or_iff_right (not_le.mpr h)]
          exact le_sub_iff_add_le
        rw [hc]
        exact ht _ (by linarith) (by linarith)
      have hi := ih _ ((card_lt_card hc).trans_eq he) (sub_nonneg.mpr hu) hg hq rfl
      have hf' : ∑ y ∈ s, a y*f y =
          (∑ y ∈ s, a y*g y) + (∑ y ∈ s.filter (fun y => f x ≤ f y), a y) * f x := by
        rw [sum_mul,sum_filter,← sum_add_distrib]
        apply sum_congr rfl
        intro y hy
        by_cases h : f x ≤ f y
        · rw [ite_eq_left h,show g y = f y-f x from max_eq_right (sub_nonneg.mpr h)]
          ring
        have hy' : f y = 0 := le_antisymm (le_of_not_gt fun hp =>
          h (hm y (mem_filter.mpr ⟨hy,hp⟩))) (hf y hy).1
        simp [g,hy',hl.le,not_le.mpr hl]
      rw [hf']
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos hl]
      exact (add_le_add hi (mul_le_mul_of_nonneg_right (ht _ hl hu) hl.le)).trans
        (le_of_eq (by ring))
    have hz : ∑ y ∈ s, a y*f y = 0 := by
      apply sum_eq_zero
      intro y hy
      have : f y = 0 := le_antisymm (le_of_not_gt fun h =>
        hp ⟨y,mem_filter.mpr ⟨hy,h⟩⟩) (hf y hy).1
      rw [this,mul_zero]
    rw [hz,abs_zero]
    exact mul_nonneg hA hB

end Energy

end
end Collatz.B2
