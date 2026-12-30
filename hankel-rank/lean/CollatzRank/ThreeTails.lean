module

public import CollatzRank.ThreeBits

/-! Finite-window rigidity, with an explicit waiting time for the periodic word. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {y : ℕ → ℚ} {q : ℚ[X]}

theorem act_tail_zero (h : act q y = 0) (i : ℕ) : act q (tailAt y i) = 0 := by
  have he : tailAt y i = act (X^i) y := by
    funext j; rw [act_X_pow]; rfl
  rw [he,← act_mul, mul_comm,act_mul,h,map_zero]

theorem triple_tails (hf : FormalState y) (hy : 0 < y 0) (hq : q ≠ 0)
    (h : act q y = 0) {a b c k : ℕ} (hk : q.natDegree ≤ k+1)
    (hab : y a ≠ y b) (hac : y a ≠ y c) (hbc : y b ≠ y c)
    (hw : ∀ i < k, branch y (a+i) = branch y (b+i) ∧ branch y (a+i) = branch y (c+i)) :
    ∀ i, branch y (a+i) = branch y (b+i) ∧ branch y (a+i) = branch y (c+i) := by
  let A := y b-y c
  let B := y c-y a
  let C := y a-y b
  have hA : A ≠ 0 := sub_ne_zero.mpr hbc
  have hB : B ≠ 0 := sub_ne_zero.mpr hac.symm
  have hC : C ≠ 0 := sub_ne_zero.mpr hab
  have hs : A+B+C = 0 := by dsimp [A,B,C]; ring
  let z := A • tailAt y a + B • tailAt y b + C • tailAt y c
  have he (i : ℕ) : z i = A*y (a+i)+B*y (b+i)+C*y (c+i) := by
    simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tailAt,
      add_comm i a,add_comm i b,add_comm i c]
  have hz : z = 0 := by
    apply act_unique hq
    · simp only [z,map_add,map_smul,act_tail_zero h,smul_zero,add_zero]
    · intro j hj
      rw [he]
      induction j with
      | zero => dsimp [A,B,C]; ring
      | succ j ih =>
        rw [← Nat.add_assoc a,← Nat.add_assoc b,← Nat.add_assoc c]
        exact three_step hf hs (ih (by omega)) (hw j (by omega))
  have hw' (i : ℕ) : A*y (a+i)+B*y (b+i)+C*y (c+i) = 0 :=
    (he i).symm.trans (congrFun hz i)
  intro j
  apply agree_three hA hB hC (hf.positive hy (a+j)) (hf.positive hy (b+j))
    (hf.positive hy (c+j)) hs (hw' j)
  rw [← branch_step hf (a+j),← branch_step hf (b+j),← branch_step hf (c+j)]
  have hw₂ := hw' (j+1)
  rw [← Nat.add_assoc a,← Nat.add_assoc b,← Nat.add_assoc c] at hw₂
  linear_combination 2*hw₂

/-- Apply the three-window argument starting at *any* position. If a
genuine coincidence of formal values prevents taking differences, it
already gives the first alternative. -/
theorem formal_pair (hf : FormalState y) (hy : 0 < y 0) (hq : q ≠ 0)
    (h : act q y = 0) (hk : 0 < q.natDegree) (t : ℕ) :
    ∃ s p : ℕ, t ≤ s ∧ 0 < p ∧ s+p ≤ t+2^q.natDegree ∧
      (y (s+p) = y s ∨ ∀ i, branch y (s+i) = branch y (s+p+i)) := by
  obtain ⟨a,b,c,hab,hbc,hc,hbits⟩ := three_bits (fun i => branch y (t+i)) (q.natDegree-1)
  rw [Nat.sub_add_cancel hk] at hc
  by_cases hdup : ∃ i j, t ≤ i ∧ i < j ∧ j ≤ t+c ∧ y i = y j
  · obtain ⟨i,j,hi,hij,hj,he⟩ := hdup
    exact ⟨i,j-i,hi,by omega,by omega,Or.inl (by rwa [Nat.add_sub_of_le hij.le,eq_comm])⟩
  have hne (i j : ℕ) (hij : i < j) (hj : j ≤ c) : y (t+i) ≠ y (t+j) :=
    fun he => hdup ⟨t+i,t+j,by omega,by omega,by omega,he⟩
  have ht := triple_tails hf hy hq h (by omega : q.natDegree ≤ q.natDegree-1+1)
    (hne a b hab hbc.le) (hne a c (by omega) le_rfl) (hne b c hbc le_rfl)
    (by simpa only [Nat.add_assoc] using hbits)
  refine ⟨t+a,b-a,by omega,by omega,by omega,Or.inr ?_⟩
  rw [Nat.add_assoc t a,Nat.add_sub_of_le hab.le]
  exact fun j => (ht j).1

end
end CollatzRank
