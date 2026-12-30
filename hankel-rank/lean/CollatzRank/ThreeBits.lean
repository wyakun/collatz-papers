module

public import CollatzRank.StateDistinct
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort

/-! A length-k bit window occurs at three ordered positions among 2^(k+1)+1
starts. A nondegenerate affine relation forces agreement of all three branches. -/

@[expose] public section
namespace CollatzRank

theorem three_bits (f : ℕ → Bool) (k : ℕ) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c ≤ 2^(k+1) ∧
      ∀ i < k, f (a+i) = f (b+i) ∧ f (a+i) = f (c+i) := by
  let w : Fin (2^(k+1)+1) → Fin k → Bool := fun j i => f (j.val+i.val)
  obtain ⟨y,hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card w (n:=2)
    (by simp [pow_succ])
  let s := Finset.univ.filter (fun j => w j = y)
  have h : 2 < s.card := hy
  let e := s.orderEmbOfFin rfl
  let i : Fin s.card := ⟨0,by omega⟩
  let j : Fin s.card := ⟨1,by omega⟩
  let l : Fin s.card := ⟨2,by omega⟩
  have hw (t : Fin s.card) : w (e t) = y :=
    (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl t)).2
  refine ⟨(e i).val,(e j).val,(e l).val, ?_, ?_, Nat.le_of_lt_succ (e l).isLt, ?_⟩
  · exact e.strictMono (show i < j from Nat.zero_lt_one)
  · exact e.strictMono (show j < l from Nat.lt_succ_self 1)
  · intro a ha
    exact ⟨congrFun ((hw i).trans (hw j).symm) ⟨a,ha⟩,
      congrFun ((hw i).trans (hw l).symm) ⟨a,ha⟩⟩

def branch (y : ℕ → ℚ) (i : ℕ) : Bool := decide (2*y (i+1) = 3*y i + 1)

theorem branch_step {y : ℕ → ℚ} (hf : FormalState y) (i : ℕ) :
    2*y (i+1) = (if branch y i then 3 else 1)*y i + (if branch y i then 1 else 0) := by
  by_cases he : 2*y (i+1) = 3*y i+1
  · simp [branch,he]
  · simpa only [branch,decide_eq_false he,Bool.false_eq_true,ite_false,one_mul,add_zero]
      using (hf i).resolve_right he

theorem three_step {y : ℕ → ℚ} {A B C : ℚ} {a b c : ℕ}
    (hf : FormalState y) (hs : A+B+C = 0) (h : A*y a+B*y b+C*y c = 0)
    (hw : branch y a = branch y b ∧ branch y a = branch y c) :
    A*y (a+1)+B*y (b+1)+C*y (c+1) = 0 := by
  have ea := branch_step hf a
  have eb := branch_step hf b
  have ec := branch_step hf c
  rw [← hw.1] at eb
  rw [← hw.2] at ec
  cases hv : branch y a <;> simp only [hv,Bool.false_eq_true,ite_false,ite_true] at ea eb ec
  · linear_combination (A*ea+B*eb+C*ec+h)/2
  · linear_combination (A*ea+B*eb+C*ec+3*h+hs)/2

theorem agree_three {A B C x y z : ℚ} {a b c : Bool}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : A+B+C = 0) (h : A*x+B*y+C*z = 0)
    (he : A*((if a then 3 else 1)*x+(if a then 1 else 0))+
          B*((if b then 3 else 1)*y+(if b then 1 else 0))+
          C*((if c then 3 else 1)*z+(if c then 1 else 0)) = 0) :
    a = b ∧ a = c := by
  have ha : A*(2*x+1) ≠ 0 := mul_ne_zero hA (by positivity)
  have hb : B*(2*y+1) ≠ 0 := mul_ne_zero hB (by positivity)
  have hc : C*(2*z+1) ≠ 0 := mul_ne_zero hC (by positivity)
  cases a <;> cases b <;> cases c <;> norm_num at he ⊢ <;>
    first | exact hc (by linarith only [he,h,hs]) | exact hb (by linarith only [he,h,hs])
          | exact ha (by linarith only [he,h,hs])

end CollatzRank
