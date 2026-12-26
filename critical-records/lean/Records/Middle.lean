module

public import Records.WindowSurvival

/-! A two-sided bridge bound at a specified middle time and its sum over an interval of bit times. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
open Collatz.Bridge (decay decay_pos)
variable {n i j m S : ℕ} {R U y : ℝ}

/-- The set of counts on an interval of translated heights. -/
def levels (j : ℕ) (U : ℝ) (N : ℕ) :=
  (range N).image (fun k => ⌊j*slope+U⌋₊-k)

def clipped (R U : ℝ) (x : Bits j) := Above slope 1 R x ∧ level x j ≤ U

lemma clipped_mass (hr : 0 ≤ R) (hu : 0 ≤ U) (j : ℕ) :
    prob slope (clipped R U (j := j)) ≤
      (R+U+1) * (constantB*(R+1)*(R+U+2)*decay j) := by
  let N := ⌊R+U⌋₊+1
  let s := levels j U N
  let u := ⌊j*slope+U⌋₊
  have hm : (u:ℝ) ≤ j*slope+U := Nat.floor_le (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) slope_bias.1.le) hu)
  have he (x : Bits j) (hx : clipped R U x) : count x ∈ s := by
    have h₁ : 0 ≤ R + level x j := hx.1 _ le_rfl
    have h₂ := hx.2
    rw [level_last] at h₁ h₂
    have h₃ : count x ≤ u := Nat.le_floor (by linarith)
    have h₄ : u-count x ≤ ⌊R+U⌋₊ := Nat.le_floor (by rw [Nat.cast_sub h₃]; linarith)
    exact mem_image.mpr ⟨u-count x,mem_range.mpr (Nat.lt_succ_of_le h₄),Nat.sub_sub_self h₃⟩
  rw [partition_count _ s he]
  have hd := decay_pos j
  have hc := constantB_pos
  have hs : (s.card:ℝ) ≤ R+U+1 := by
    have ht : s.card ≤ N := card_image_le.trans (card_range N).le
    apply (show (s.card:ℝ) ≤ N by exact_mod_cast ht).trans
    unfold N
    push_cast
    linarith [Nat.floor_le (add_nonneg hr hu)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro k _
  by_cases ht : ∃ w : Bits j, clipped R U w ∧ count w = k
  · obtain ⟨w,hw,hk⟩ := ht
    have hh : 0 ≤ R+level w j := hw.1 _ le_rfl
    apply (unit_cost hr hh (fun x : Bits j => clipped R U x ∧ count x = k) ?_).trans
    · have := hw.2
      gcongr
    rintro x ⟨hx,hx'⟩
    have hd' : level x j = level w j := by rw [level_last,level_last,hx',hk]
    exact ⟨hx.1,by rw [hd'],by rw [hd']; linarith⟩
  rw [prob_empty _ (fun x hx => ht ⟨x,hx⟩)]
  positivity

def atCut (R U y : ℝ) (i : ℕ) (x : Bits S) :=
  Above slope 1 R x ∧ level x S = y ∧ level x i ≤ U

def middleCost (R U y : ℝ) := (constantB*(R+U+1)*(max 0 (R+y)+2)) *
  ((R+U+1) * (constantB*(R+1)*(R+U+2)))

lemma middle_nn (hr : 0 ≤ R) (hu : 0 ≤ U) (y : ℝ) : 0 ≤ middleCost R U y := by
  have := constantB_pos
  have ht := le_max_left (0:ℝ) (R+y)
  unfold middleCost
  positivity

lemma cut_mass (hr : 0 ≤ R) (hu : 0 ≤ U) (i j : ℕ) (y : ℝ) :
    prob slope (atCut R U y i (S := i+j)) ≤ middleCost R U y * decay i * decay j := by
  let C := constantB*(R+U+1)*(max 0 (R+y)+2)*decay j
  have hc := constantB_pos
  have hd := decay_pos j
  have ht := le_max_left (0:ℝ) (R+y)
  have hn : 0 ≤ C := by unfold C; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left (clipped_mass hr hu i) hn).trans _)
  · rw [prob,E_append,prob,← E_mul]
    apply E_mono slope_bias
    intro u
    have hs (v : Bits j) (hv : atCut R U y i (Fin.append u v)) :
        clipped R U u ∧ Above slope 1 (R+level u i) v ∧ R+level u i+level v j = R+y := by
      obtain ⟨ha,hb,he⟩ := hv
      rw [level_left u v le_rfl] at he
      rw [level_right u v le_rfl] at hb
      refine ⟨⟨?_,he⟩,?_,by linarith⟩
      · intro k hk
        have hk' : 0 ≤ R+level (Fin.append u v) k := ha k (by omega)
        rwa [level_left u v hk] at hk'
      intro k hk
      have hk' : 0 ≤ R+level (Fin.append u v) (i+k) := ha _ (by omega)
      rw [level_right u v hk,← add_assoc] at hk'
      exact hk'
    by_cases he : clipped R U u
    · rw [ite_eq_left he,mul_one]
      have hh : 0 ≤ R+level u i := he.1 _ le_rfl
      apply (unit_cost hh ht (fun v : Bits j => atCut R U y i (Fin.append u v)) ?_).trans
      · unfold C
        have := he.2
        gcongr
      intro v hv
      obtain ⟨_,ha,hb⟩ := hs v hv
      have hw : 0 ≤ R+level u i+level v j := ha j le_rfl
      refine ⟨ha,?_,?_⟩
      · exact max_le hw hb.ge
      linarith [le_max_right (0:ℝ) (R+y)]
    rw [ite_eq_right he,mul_zero]
    have he' (v : Bits j) : ¬ atCut R U y i (Fin.append u v) := fun hv => he (hs v hv).1
    simp [he']
  exact le_of_eq (by unfold C middleCost; ring)

def middle (R U y : ℝ) (J m : ℕ) (x : Bits S) :=
  Above slope 1 R x ∧ level x S = y ∧ ∃ i ≤ S, J ≤ i ∧ m ≤ S-i ∧ level x i ≤ U

theorem middle_bound (hr : 0 ≤ R) (hu : 0 ≤ U) (S J m : ℕ) (y : ℝ) :
    prob slope (middle R U y J m (S := S)) ≤
      (S+1:ℝ)*middleCost R U y * decay J * decay m := by
  let A := (range (S+1)).filter (fun i => J ≤ i ∧ m ≤ S-i)
  let P (i : ℕ) := atCut R U y i (S := S)
  have h₀ : prob slope (middle R U y J m (S := S)) ≤ ∑ i ∈ A, prob slope (P i) := by
    let f (i : ℕ) (w : Bits S) : ℝ := if P i w then 1 else 0
    have he : (∑ i ∈ A, prob slope (P i)) = E slope (fun w => ∑ i ∈ A, f i w) := by
      rw [E_sum]
      exact sum_congr rfl (fun i _ => rfl)
    rw [he]
    apply E_mono slope_bias
    intro x
    have hn (i : ℕ) (_ : i ∈ A) : 0 ≤ f i x := by unfold f; split <;> norm_num
    split
    · rename_i hx
      obtain ⟨ha,hb,i,hi,hj,hm,hu'⟩ := hx
      have ht : i ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),hj,hm⟩
      apply le_trans _ (single_le_sum hn ht)
      exact (ite_eq_left (show P i x from ⟨ha,hb,hu'⟩)).ge
    exact sum_nonneg hn
  have hc := middle_nn hr hu y
  have hd := decay_pos J
  have he := decay_pos m
  have hA : (A.card:ℝ) ≤ S+1 := by
    exact_mod_cast (show A.card ≤ S+1 from (card_filter_le _ _).trans (card_range _).le)
  apply h₀.trans
  rw [mul_assoc,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi',hj,hm⟩ := mem_filter.mp hi
  have hi'' := Nat.le_of_lt_succ (mem_range.mp hi')
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi''
  rw [Nat.add_sub_cancel_left] at hm
  apply (cut_mass hr hu i k y).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (decay_antitone hj)
    (decay_antitone hm) (decay_pos _).le hd.le) hc

end
end Collatz.B2
