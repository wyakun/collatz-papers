module

public import Collatz.Rates.Barrier
public import Collatz.Rates.Minimum

/-!
# Ballot lower bounds by cyclic permutations

Every starting index is counted. Periodic words require no separate
normalization.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {n k : ℕ} {q e : ℝ}

def rot (i : Fin n) (w : Bits n) : Bits n := fun j => w (i+j)

lemma add_perm (i : Fin n) : Function.Bijective (fun j => i+j) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,rfl⟩
  intro a b h
  have he := congrArg Fin.val h
  simp only [Fin.val_add_eq_ite] at he
  apply Fin.ext
  split_ifs at he <;> omega

noncomputable def rotEquiv (i : Fin n) : Equiv.Perm (Bits n) :=
  (Equiv.ofBijective _ (add_perm i)).symm.arrowCongr (Equiv.refl _)

lemma rot_apply (i : Fin n) (w : Bits n) : rotEquiv i w = rot i w := rfl

lemma ones_rot (i : Fin n) (w : Bits n) (hk : k ≤ n) :
    ones w i.val + ones (rot i w) k =
      if i.val+k < n then ones w (i.val+k) else count w + ones w (i.val+k-n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ones_succ _ hk,← Nat.add_assoc,ih (by omega),rot]
    by_cases h : i.val+k < n
    · rw [ite_eq_left h,show i+(⟨k,hk⟩ : Fin n) = ⟨i.val+k,h⟩ by
        apply Fin.ext
        rw [Fin.val_add_eq_ite]
        simp [not_le.mpr h]]
      rw [← ones_succ w h,← Nat.add_assoc]
      split
      · rfl
      · rw [show i.val+k+1 = n by omega,Nat.sub_self,ones_zero,Nat.add_zero]
        rfl
    have hh : i.val+k-n < n := by omega
    rw [ite_eq_right h,ite_eq_right (show ¬i.val+(k+1) < n by omega),
      show i+(⟨k,hk⟩ : Fin n) = ⟨i.val+k-n,hh⟩ by
        apply Fin.ext
        rw [Fin.val_add_eq_ite]
        simp [le_of_not_gt h]]
    rw [Nat.add_assoc,← ones_succ w hh,show i.val+(k+1)-n = i.val+k-n+1 by omega]

lemma count_rot (i : Fin n) (w : Bits n) : count (rotEquiv i w) = count w := by
  have h := ones_rot i w le_rfl
  rw [ite_eq_right (by omega),Nat.add_sub_cancel] at h
  rw [rot_apply]
  change ones (rot i w) n = _
  omega

lemma height_rot (i : Fin n) (w : Bits n) (hk : k ≤ n) :
    height q e w i.val + height q e (rot i w) k =
      if i.val+k < n then height q e w (i.val+k)
      else height q e w n + height q e w (i.val+k-n) := by
  have h := congrArg (fun x : ℕ => (x:ℝ)) (ones_rot i w hk)
  split_ifs at h ⊢ with h1
  · unfold height
    push_cast at h ⊢
    rw [← h]
    ring
  unfold height
  unfold count at h
  rw [Nat.cast_sub (le_of_not_gt h1)]
  push_cast at h ⊢
  rw [show (ones (rot i w) k:ℝ) = ones w n + ones w (i.val+k-n) - (ones w i.val:ℝ)
    by linarith only [h]]
  ring

lemma height_increment (hq : Bias q) (he : e = 1 ∨ e = -1) (w : Bits n)
    (i : ℕ) (hi : i < n) :
    height q e w (i+1) ≤ height q e w i + 1 := by
  unfold height
  rw [ones_succ _ hi]
  rcases he with h|h <;> subst e <;> cases w ⟨i,hi⟩ <;>
    simp only [Bool.toNat_false,Bool.toNat_true,Nat.cast_one,Nat.cast_zero,Nat.cast_add] <;>
    linarith [hq.1,hq.2]

theorem good_rotations (hq : Bias q) (he : e = 1 ∨ e = -1) (w : Bits n) :
    height q e w n ≤ ∑ i : Fin n, if Above q e 0 (rot i w) then (1:ℝ) else 0 := by
  refine minimum_count (height q e w) (height_zero _ _ _) (height_increment hq he w)
    _ (fun i => by split <;> norm_num) ?_
  intro i ha hb
  have h : Above q e 0 (rot i w) := by
    intro k hk
    have hh := height_rot (q := q) (e := e) i w hk
    split_ifs at hh
    · linarith only [hh,ha (i.val+k) (by omega) (by omega)]
    linarith only [hh,hb (i.val+k-n) (by omega)]
  simp [h]

/-- The law of the word and the slope of the barrier may differ. -/
theorem rotation_bound {θ D : ℝ} (hq : Bias q) (hθ : Bias θ)
    (he : e = 1 ∨ e = -1) (P : Bits n → Prop)
    (hp : ∀ u v, count u = count v → (P u ↔ P v))
    (hd : ∀ w, P w → D ≤ height θ e w n) :
    D * prob q P ≤ n * prob q (fun w => P w ∧ Above θ e 0 w) := by
  let I (i : Fin n) (w : Bits n) : ℝ :=
    if P (rot i w) ∧ Above θ e 0 (rot i w) then 1 else 0
  have hw (w : Bits n) : D * (if P w then (1:ℝ) else 0) ≤ ∑ i, I i w := by
    by_cases h : P w
    · rw [ite_eq_left h,mul_one]
      refine (hd w h).trans ((good_rotations hθ he w).trans ?_)
      apply sum_le_sum
      intro i _
      have hh := (hp (rot i w) w (count_rot i w)).mpr h
      simp [I,hh]
    rw [ite_eq_right h,mul_zero]
    exact sum_nonneg fun i _ => by unfold I; split <;> norm_num
  have hh := E_mono hq hw
  rw [E_mul,E_sum q univ I] at hh
  have hei (i : Fin n) : E q (I i) = prob q (fun w => P w ∧ Above θ e 0 w) :=
    by
      rw [← prob_equiv q (rotEquiv i) (count_rot i) (fun w => P w ∧ Above θ e 0 w)]
      unfold prob
      apply E_congr
      intro w
      simp only [I,rot_apply]
      by_cases hi : P (rot i w) ∧ Above θ e 0 (rot i w) <;> simp [hi]
  simp only [hei,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh

end Collatz.Rates
