module

public import Histories.Parent
public import Mathlib.Data.Finset.Max

/-! Spacing of new children of one parent. The reciprocal sum uses a bound uniform in the number of exponents. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

variable {S : Finset ℕ}

lemma sparse_card (hn : 0 < n) (hp : ∀ x ∈ S, x ∈ fresh n ∧ parent n x = y)
    (hl : ∀ x ∈ S, liftNo n x ≤ 2^k) : S.card ≤ k+1 := by
  let f := fun x => min (lastGap n x-1) k
  rw [← card_range (k+1)]
  apply card_le_card_of_injOn f
  · intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))
  intro x hx z hz he
  obtain ⟨hxf,hxp⟩ := hp x hx
  obtain ⟨hzf,hzp⟩ := hp z hz
  have hxl := ((fresh_iff hn).mp hxf).1
  have hzl := ((fresh_iff hn).mp hzf).1
  have ha := hxp.trans hzp.symm
  have h₁ := gap_pos (mem_labels.mp hxl).1.1 n
  have h₂ := gap_pos (mem_labels.mp hzl).1.1 n
  unfold f at he
  by_cases h : lastGap n x = lastGap n z
  · exact child_unique hxl hzl ha h
  have hc := lift_mod ha (show k < lastGap n x by omega) (show k < lastGap n z by omega)
  have hx' := lift_pos hn hxf
  have hz' := lift_pos hn hzf
  have eq : liftNo n x-1 ≡ liftNo n z-1 [MOD 2^k] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel hx',Nat.sub_add_cancel hz']
  have he' := eq.eq_of_lt_of_lt (by have := hl x hx; omega) (by have := hl z hz; omega)
  exact lift_unique hxl hzl ha (by omega)

def harmonic (d : ℕ) : ℝ := 1 + ∑ k ∈ range d, 1/(1+(2:ℝ)^k)

lemma harmonic_step (d : ℕ) :
    harmonic (d+1) = harmonic d + 1/(1+(2:ℝ)^d) := by
  rw [harmonic,harmonic,sum_range_succ,add_assoc]

lemma harmonic_tail (d : ℕ) (hd : 4 ≤ d) : harmonic d + 2/2^d ≤ 227/100 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [harmonic,sum_range_succ]
  | succ d hd' ih =>
    rw [harmonic_step,pow_succ]
    have h : (1:ℝ)/(1+2^d) ≤ 1/2^d := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    rw [show (2:ℝ)/(2^d*2) = 1/2^d by ring]
    simp only [div_eq_mul_inv] at ih h ⊢
    linarith only [ih,h]

lemma harmonic_sharp (d : ℕ) : harmonic d ≤ 227/100 * (1-1/2^(d+1)) := by
  by_cases hd : d < 4
  · interval_cases d <;> norm_num [harmonic,sum_range_succ]
  have h := harmonic_tail d (le_of_not_gt hd)
  rw [pow_succ, show (1:ℝ)/(2^d*2) = (1/2^d)/2 by ring]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h,show (0:ℝ) ≤ (2^d)⁻¹ by positivity]

lemma harmonic_bound (d : ℕ) : harmonic d ≤ 227/100 :=
  le_trans (harmonic_sharp _) (mul_le_of_le_one_right (by norm_num)
    (sub_le_self _ (by positivity)))

lemma sparse_harmonic (hn : 0 < n) (hp : ∀ x ∈ S, x ∈ fresh n ∧ parent n x = y) :
    ∑ x ∈ S, (1:ℝ)/liftNo n x ≤ harmonic (S.card-1) := by
  suffices h : ∀ d : ℕ, ∀ T : Finset ℕ, T ⊆ S → T.card = d →
      ∑ x ∈ T, (1:ℝ)/liftNo n x ≤ harmonic (d-1) from h _ S (Subset.refl _) rfl
  intro d
  induction d with
  | zero =>
    intro T _ he
    simp [card_eq_zero.mp he,harmonic]
  | succ d ih =>
    intro T hs he
    obtain ⟨x,hx,hmax⟩ := exists_max_image T (liftNo n)
      (card_pos.mp (by omega))
    rw [← sum_erase_add _ _ hx]
    have her : (T.erase x).card = d := by rw [card_erase_of_mem hx,he]; omega
    cases d with
    | zero =>
      rw [card_eq_zero.mp her,sum_empty,zero_add]
      have h₁ : (1:ℝ) ≤ liftNo n x := by exact_mod_cast lift_pos hn (hp x (hs hx)).1
      simpa [harmonic] using one_div_le_one_div_of_le one_pos h₁
    | succ k =>
      have hcard : 2^k < liftNo n x := by
        by_contra! hh
        have := sparse_card (y := y) (k := k) (S := T) hn
          (fun z hz => hp z (hs hz)) (fun z hz => (hmax z hz).trans hh)
        omega
      have h' : 1+(2:ℝ)^k ≤ liftNo n x := by
        exact_mod_cast (show 1+2^k ≤ liftNo n x by omega)
      have hi := ih (T.erase x) ((erase_subset _ _).trans hs) her
      rw [Nat.succ_sub_one,harmonic_step]
      exact add_le_add hi (one_div_le_one_div_of_le (by positivity) h')

lemma sparse_bound (hn : 0 < n) (y : ℕ) :
    ∑ x ∈ (fresh n).filter (fun x => parent n x = y), (1:ℝ)/liftNo n x ≤ 227/100 :=
  (sparse_harmonic (y := y) hn (fun _ h => mem_filter.mp h)).trans (harmonic_bound _)

def meanJump (n : ℕ) := (∑ y ∈ active n, jump n y) / (3:ℝ)^n

theorem births_bound (hn : 0 < n) : births n ≤ 227/200 * meanJump n := by
  have hall : ∀ x ∈ fresh n, parent n x ∈ active n :=
    fun _ hx => parent_active hn ((fresh_iff hn).mp hx).1
  rw [births,← sum_fiberwise_of_maps_to hall]
  calc
    _ ≤ ∑ y ∈ active n, (jump n y / (2*3^n)) * (227/100) := by
      apply sum_le_sum
      intro y hy
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (sparse_bound hn y)
        (div_nonneg (jump_nn (mem_rows.mp (mem_active.mp hy).1).2 _) (by positivity)))
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      obtain ⟨hf,he⟩ := mem_filter.mp hx
      rw [← he]
      exact arrival_cost hn hf
    _ = _ := by rw [← sum_mul, ← Finset.sum_div,meanJump]; ring

end
end Collatz.Histories
