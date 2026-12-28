module
public import Crossings.Geometry.Basic

/-! Cutoff estimates before passing to any limit. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry
open Filter Set MeasureTheory Function
open scoped Topology

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
theorem log_rate : Real.log (3/2) = Real.log 3 - Real.log 2 :=
  Real.log_div (by norm_num) (by norm_num)
theorem log_rate_pos : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
theorem log_rate_le : Real.log (3/2) ≤ Real.log 2 :=
  Real.log_le_log (by norm_num) (by norm_num)
theorem gamma_log_two : gamma * Real.log 2 = Real.log 3 :=
  div_mul_cancel₀ _ log_two_pos.ne'

theorem ht_nonneg (x i : ℕ) : 0 ≤ ht x i := by
  apply Real.log_nonneg
  simp

theorem ht_eq_bits (x i : ℕ) : ht x i = bits (step^[i] x) * Real.log 2 :=
  (div_mul_cancel₀ _ log_two_pos.ne').symm

theorem step_rates (x i : ℕ) :
    -Real.log 2 ≤ ht x (i+1) - ht x i ∧ ht x (i+1) - ht x i ≤ Real.log (3/2) := by
  unfold ht
  rw [iterate_succ_apply']
  let y := step^[i] x
  have a : (y:ℝ)+1 ≤ 2*((step y:ℝ)+1) := by
    exact_mod_cast (show y+1 ≤ 2*(step y+1) by rw [step]; split <;> omega)
  have b : 2*((step y:ℝ)+1) ≤ 3*((y:ℝ)+1) := by
    exact_mod_cast (show 2*(step y+1) ≤ 3*(y+1) by rw [step]; split <;> omega)
  have ha := Real.log_le_log (by positivity) a
  have hb := Real.log_le_log (by positivity) b
  rw [Real.log_mul (by norm_num) (by positivity)] at ha hb
  rw [Real.log_mul (by norm_num) (by positivity)] at hb
  rw [log_rate]
  constructor <;> linarith

theorem rates (x : ℕ) {i j : ℕ} (le : i ≤ j) :
    -Real.log 2 * ((j:ℝ)-i) ≤ ht x j - ht x i ∧
    ht x j - ht x i ≤ Real.log (3/2) * ((j:ℝ)-i) := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    push_cast
    constructor <;> linarith [ih.1,ih.2,(step_rates x j).1,(step_rates x j).2]

theorem ht_dist (x i j : ℕ) :
    dist (ht x i) (ht x j) ≤ Real.log 2 * dist (i:ℝ) j := by
  wlog h : j ≤ i generalizing i j
  · rw [dist_comm,dist_comm (i:ℝ)]
    exact this j i (le_of_not_ge h)
  have ht' : (j : ℝ) ≤ i := by exact_mod_cast h
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'), abs_le]
  rw [← neg_mul]
  exact ⟨(rates x h).1,(rates x h).2.trans (mul_le_mul_of_nonneg_right log_rate_le
    (sub_nonneg.mpr ht'))⟩

theorem last_le (x J : ℕ) (a : ℝ) : last x J a ≤ J := by
  unfold last
  dsimp
  split
  · rename_i h
    exact Nat.le_of_lt_succ (Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.max'_mem _ h)).1)
  · exact Nat.zero_le _

theorem le_last (x : ℕ) {J i : ℕ} {a : ℝ} (hi : i ≤ J) (ha : ht x i ≤ a) :
    i ≤ last x J a := by
  let F := (Finset.range (J+1)).filter (fun j => ht x j ≤ a)
  have hm : i ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),ha⟩
  unfold last
  rw [dite_eq_left (show F.Nonempty from ⟨i,hm⟩)]
  exact Finset.le_max' _ _ hm

theorem last_mem {x J i : ℕ} {a : ℝ} (hi : i ≤ J) (ha : ht x i ≤ a) :
    ht x (last x J a) ≤ a := by
  let F := (Finset.range (J+1)).filter (fun j => ht x j ≤ a)
  have hm : i ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),ha⟩
  have ne : F.Nonempty := ⟨i,hm⟩
  unfold last
  rw [dite_eq_left ne]
  exact (Finset.mem_filter.mp (Finset.max'_mem F ne)).2

theorem last_mono (x J : ℕ) : Monotone (last x J) := by
  intro a b h
  by_cases m : ∃ i ≤ J, ht x i ≤ a
  · obtain ⟨i,hi,ha⟩ := m
    exact le_last x (last_le _ _ _) ((last_mem hi ha).trans h)
  have ne : ¬ ((Finset.range (J+1)).filter (fun i => ht x i ≤ a)).Nonempty := by
    rintro ⟨i,hi⟩
    obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hi
    exact m ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hm),hu⟩
  unfold last
  rw [dite_eq_right ne]
  exact Nat.zero_le _

theorem even_le (x i : ℕ) : even x i ≤ i := Nat.sub_le _ _

theorem even_mono (x : ℕ) : Monotone (even x) := by
  intro i j hij
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hij
  unfold even
  rw [split_ones]
  have := ones_le r (step^[i] x)
  omega

theorem even_add (x i r : ℕ) :
    even x (i+r) = even x i + even (step^[i] x) r := by
  unfold even
  rw [split_ones]
  have := ones_le r (step^[i] x)
  have := ones_le i x
  omega

theorem even_step (x i : ℕ) :
    (even x (i+1) : ℝ) = even x i + 1 - ((step^[i] x % 2 : ℕ) : ℝ) := by
  rw [even_add, Nat.cast_add]
  unfold even
  rw [ones_succ 0]
  have t : ones (word 0 (step (step^[i] x))) = 0 := by simp [ones]
  rw [t,add_zero,Nat.cast_sub (show step^[i] x % 2 ≤ 1 by omega),Nat.cast_one]
  ring

theorem ht_min (x : ℕ) {i j : ℕ} (h : i ≤ j) :
    ∃ k ∈ Icc i j, ht x k = sInf (ht x '' Icc i j) := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image (Finset.Icc i j) (ht x)
    ⟨i, Finset.mem_Icc.mpr ⟨le_rfl,h⟩⟩
  refine ⟨k, Finset.mem_Icc.mp hk, IsLeast.csInf_eq ?_ |>.symm⟩
  refine ⟨⟨k,Finset.mem_Icc.mp hk,rfl⟩,?_⟩
  rintro _ ⟨l,hl,rfl⟩
  exact hm _ (Finset.mem_Icc.mpr hl)

theorem ht_min_le (x : ℕ) {i j k : ℕ} (h : k ∈ Icc i j) :
    sInf (ht x '' Icc i j) ≤ ht x k :=
  csInf_le ((finite_Icc i j).image _).bddBelow (mem_image_of_mem _ h)

end Crossings.Geometry
