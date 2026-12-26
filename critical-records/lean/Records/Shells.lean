module

public import Records.Weighted

/-! Partition of the least representatives in a critical band. The side length is a function of the actual duration. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

def side (S j : ℕ) := N (S-j)
def window (j S : ℕ) := blank (side S j) (side S j)
def shell (D : ℝ) (n j : ℕ) (t : ℝ) := pool (window j) D n t
def stock (D : ℝ) (n l : ℕ) :=
  (range (l+1)).biUnion fun j => shell D n j 0
def portionSize (j : ℕ) := 1/(N (j+1):ℝ)

lemma side_pos (S j : ℕ) : 0 < side S j := N_pos _
lemma side_real (S j : ℕ) : 0 < (side S j:ℝ) := N_real _
lemma part_pos (j : ℕ) : 0 < portionSize j := div_pos one_pos (N_real _)

lemma side_limit (S j : ℕ) : 2*side S j ≤ N (S+1) := by
  rw [side,N,N,pow_succ',mul_le_mul_iff_right₀ (by decide : 0 < (2:ℕ))]
  exact pow_le_pow_right₀ (by decide) (by omega)

lemma full_width (hj : j ≤ S) : N j * side S j = N S := by
  simp only [N,side,← pow_add,Nat.add_sub_of_le hj]

lemma side_double (hj : j < S) : 2*side S (j+1) = side S j := by
  unfold side N
  rw [← pow_succ',show S-(j+1)+1 = S-j by omega]

lemma side_anti (S : ℕ) : Antitone (side S) := by
  intro i j h
  exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.sub_le_sub_left h S)

lemma side_weight (hj : j ≤ S) : unitWeight (window j S) S = portionSize j := by
  rw [window,blank_weight,portionSize,div_eq_div_iff (N_real _).ne' (N_real _).ne',one_mul]
  exact_mod_cast (show side S j * N (j+1) = N (S+1) by
    rw [N_add,N_add,← mul_assoc,mul_comm (side S j),full_width hj])

lemma in_window : (window j S).accepts X ↔ side S j ≤ X ∧ X < 2*side S j := by
  rw [window,blank_iff,← two_mul]
  exact_mod_cast (Iff.rfl : side S j ≤ X ∧ X < 2*side S j ↔ _)

lemma mem_shell (hn : 0 < n) :
    X ∈ shell D n j t ↔ time n X ∈ Band.slots D n ∧
      (side (time n X) j ≤ X ∧ X < 2*side (time n X) j) ∧ retained n t X := by
  rw [shell,mem_pool hn,in_window]

lemma sep {i : ℕ} (hij : i < j) (hj : j ≤ S) : 2*side S j ≤ side S i := by
  have hi : i < S := by omega
  rw [← side_double hi]
  exact Nat.mul_le_mul_left _ (side_anti S hij)

lemma disjoint_shell (D : ℝ) (hn : 0 < n) (hl : l ≤ n) :
    (↑(range (l+1)) : Set ℕ).PairwiseDisjoint (fun j => shell D n j 0) := by
  intro i hi j hj hij
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  apply Finset.disjoint_left.mpr
  intro X hX hY
  obtain ⟨_,⟨ha,hb⟩,hr⟩ := (mem_shell hn).mp hX
  obtain ⟨_,⟨hc,hd⟩,_⟩ := (mem_shell hn).mp hY
  have hs := time_ge hr.1 n
  rcases lt_or_gt_of_ne hij with h|h
  · have := sep h (show j ≤ time n X by omega)
    omega
  have := sep h (show i ≤ time n X by omega)
  omega

lemma mem_stock (hn : 0 < n) (hl : l ≤ n) :
    X ∈ stock D n l ↔ time n X ∈ Band.slots D n ∧ retained n 0 X ∧
      side (time n X) l ≤ X ∧ X < N (time n X+1) := by
  induction l with
  | zero =>
    simp only [stock,Nat.zero_add,range_one, singleton_biUnion,mem_shell hn,side,
      Nat.sub_zero,N,pow_succ' 2 (time n X)]
    tauto
  | succ l ih =>
    rw [stock,range_add_one,biUnion_insert,← stock,mem_union,ih (by omega),mem_shell hn]
    constructor
    · rintro (⟨hs,⟨ha,hb⟩,hr⟩|⟨hs,hr,ha,hb⟩)
      · exact ⟨hs,hr,ha,hb.trans_le (side_limit _ _)⟩
      exact ⟨hs,hr,(side_anti _ (Nat.le_succ _)).trans ha,hb⟩
    rintro ⟨hs,hr,ha,hb⟩
    rcases lt_or_ge X (side (time n X) l) with he|he
    · have hi := time_ge hr.1 n
      exact Or.inl ⟨hs,⟨ha,by rwa [side_double (show l < time n X by omega)]⟩,hr⟩
    exact Or.inr ⟨hs,hr,he,hb⟩

end Energy

end
end Collatz.B2
