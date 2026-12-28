module

public import Weights.Drift

/-! A compactly supported piecewise linear function shows why a one-bit
barrier must distinguish residues, even at bounded admissible heights. -/

@[expose] public section

namespace Collatz.Weights

open B2 Real

noncomputable section
namespace Scalar

/-- The graph of the piecewise linear function in Proposition 6.1. -/
def profile (x y : ℝ) : Prop :=
  (x ≤ 2 ∧ y = 0) ∨
  (2 < x ∧ x ≤ 3 ∧ y = 85 * (x - 2)) ∨
  (3 < x ∧ x ≤ 4 ∧ y = 85 + 8 * (x - 3)) ∨
  (4 < x ∧ x ≤ 6 ∧ y = 93 + 57 * (x - 4) / 2) ∨
  (6 < x ∧ x ≤ 8 ∧ y = 150 + 9 * (x - 6) / 2) ∨
  (8 < x ∧ x ≤ 12 ∧ y = 159 + 43 * (x - 8) / 4) ∨
  (12 < x ∧ x ≤ 16 ∧ y = 202 + 13 * (x - 12) / 4) ∨
  (16 < x ∧ x ≤ 24 ∧ y = 215 + 34 * (x - 16) / 8) ∨
  (24 < x ∧ x ≤ 48 ∧ y = 249 + 46 * (x - 24) / 24) ∨
  (48 < x ∧ x ≤ 96 ∧ y = 295 + 45 * (x - 48) / 48) ∨
  (96 < x ∧ x ≤ 192 ∧ y = 340 + 41 * (x - 96) / 96) ∨
  (192 < x ∧ x ≤ 384 ∧ y = 381 + 31 * (x - 192) / 192) ∨
  (384 < x ∧ x ≤ 768 ∧ y = 412 + 6 * (x - 384) / 384) ∨
  (768 < x ∧ x ≤ 8192 ∧ y = 418 - 418 * (x - 768) / 7424) ∨
  (8192 < x ∧ y = 0)

set_option maxHeartbeats 1000000 in
lemma covered (x : ℝ) : ∃ y, profile x y := by
  unfold profile
  simp only [exists_or, ← and_assoc, exists_and_left, exists_eq]
  grind (splits := 40)

def tent (x : ℝ) : ℝ := (covered x).choose

lemma point (x : ℝ) : profile x (tent x) := (covered x).choose_spec

theorem tent_zero {x : ℝ} (hx : x ≤ 2) : tent x = 0 := by
  have ht := point x
  unfold profile at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> linarith only [h,hx]

theorem tent_top {x : ℝ} (hx : 8192 < x) : tent x = 0 := by
  have ht := point x
  unfold profile at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> linarith only [h,hx]

theorem tent_mid : tent 3 = 85 := by
  have ht := point 3
  norm_num [profile] at ht
  exact ht

theorem tent_bounds (x : ℝ) : 0 ≤ tent x ∧ tent x ≤ 418 := by
  have ht := point x
  unfold profile at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> constructor <;> linarith only [h]

set_option maxHeartbeats 8000000 in
theorem margin {x : ℝ} (hl : 2 ≤ x) (hu : x ≤ 8192) :
    483 * tent x + 157/8 ≤ 250 * (tent ((3*x+8)/2) + tent (x/2)) := by
  have h1 := point x
  have h2 := point ((3*x+8)/2)
  have h3 := point (x/2)
  unfold profile at h1 h2 h3
  rcases h1 with ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha
  all_goals
    rcases h2 with hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb|hb
    all_goals try (exfalso; linarith only [hl,hu,ha,hb])
    all_goals
      rcases h3 with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc <;> linarith only [hl,hu,ha,hb,hc]

theorem margin_eq :
    483 * tent 384 + 157/8 = 250 * (tent ((3*384+8)/2) + tent (384/2)) := by
  have h1 := point 384
  have h2 := point ((3*384+8)/2)
  have h3 := point (384/2)
  norm_num [profile] at h1 h2 h3 ⊢
  rw [h1,h2,h3]
  norm_num

theorem tent_cost {x : ℝ} (hx : 2 < x) (ht : x ≤ 8192) :
    483 * tent x ≤ 250 * (tent ((3*x+8)/2) + tent (x/2)) := by
  linarith only [margin hx.le ht]

lemma price_floor : 250 * (20001/20000) ≤ 483 * price theta := by
  have hl : ((3:ℝ)/2) ^ p ≤ 483/(250*(20001/20000)) * (630929752/10^9) :=
    Grid.one_cost _ (by norm_num) (by norm_num) (by norm_num)
  have hp := (price_pos theta).le
  have h := mul_le_mul_of_nonneg_left hl hp
  rw [Grid.tilt_true] at h
  linarith only [Grid.width.1,h]

def numerator (w : ℕ) : Prop := 8 ∣ w ∨ w = 2 ∨ w = 4 ∨ w = 7 ∨ w = 10

lemma precedes {a w : ℕ} (ha : 0 < a) (hw : numerator w) (hr : 2^a*w%3 = 2) :
    ∃ v : ℕ, numerator v ∧ 2^a*w = 3*v+8 := by
  have he : 8 ∣ 2^a*w ∨ 2^a*w = 14 ∨ 2^a*w = 20 := by
    rcases hw with h|h
    · exact Or.inl (dvd_mul_of_dvd_right h _)
    by_cases hu : 3 ≤ a
    · exact Or.inl (dvd_mul_of_dvd_left (pow_dvd_pow 2 hu) _)
    have ht : a = 1 ∨ a = 2 := by omega
    rcases ht with rfl|rfl <;> norm_num at hr ⊢ <;> omega
  refine ⟨(2^a*w-8)/3, ?_⟩
  unfold numerator
  omega

/-- Bound the table at all depths on the specified dyadic residues. -/
theorem dyadic (n : ℕ) {y w : ℕ} (hw : numerator w) (he : 8*y ≡ w [MOD 3^n]) :
    (8:ℝ) * table n y ≤ w := by
  induction n generalizing y w with
  | zero => simp [table]
  | succ n ih =>
    rw [table, mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    apply Finset.sup'_le
    intro a _
    rw [entry]
    split
    · rename_i hl
      obtain ⟨_,hs⟩ := legal_step hl
      have h : 3*(8*prev y a)+8 ≡ 2^a*w [MOD 3^(n+1)] := by
        rw [show 3*(8*prev y a)+8 = 2^a*(8*y) by rw [mul_left_comm (2^a),hs]; ring]
        exact he.mul_left _
      have hv := h.symm.of_dvd (show 3 ∣ 3^(n+1) from dvd_pow_self _ (by omega))
      obtain ⟨v,hn,ht⟩ := precedes hl.1 hw (by unfold Nat.ModEq at hv; omega)
      rw [ht,pow_succ'] at h
      have hr := Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (h.add_right_cancel' 8)
      have heq : (2:ℝ)^a*w = 3*v+8 := by exact_mod_cast ht
      rw [up,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [heq, ih hn hr]
    positivity

lemma small {x : ℝ} (hx : 1/4 < x) : pass 398581 x := by
  refine ⟨by decide, by decide, ?_⟩
  have h := dyadic depth (y := 398581) (w := 2) (by norm_num [numerator]) (by decide)
  push_cast at h
  linarith

lemma middle {x : ℝ} (hx : 1/2 < x) : pass 797162 x := by
  refine ⟨by decide, by decide, ?_⟩
  have h := dyadic depth (y := 797162) (w := 4) (by norm_num [numerator]) (by decide)
  push_cast at h
  linarith

lemma up_small {x : ℝ} (hx : 1/4 < x) : pass (child 398581 true) ((3*x+1)/2) := by
  change pass 597872 _
  refine ⟨by decide, by decide, ?_⟩
  have h := dyadic depth (y := 597872) (w := 7) (by norm_num [numerator]) (by decide)
  push_cast at h
  linarith

lemma up_middle {x : ℝ} (hx : 1/2 < x) : pass (child 797162 true) ((3*x+1)/2) := by
  change pass 398582 _
  refine ⟨by decide, by decide, ?_⟩
  have h := dyadic depth (y := 398582) (w := 10) (by norm_num [numerator]) (by decide)
  push_cast at h
  linarith

def sites : Finset ℕ := {398581,797162,398582,597872}

/-- At some common admissible height at most 1024, two of the four residues have different values.
    No regularity of the potential in either variable is assumed. -/
theorem residue_needed (b : Barrier) :
    ∃ s ∈ sites, ∃ r ∈ sites, ∃ x : ℝ, x ≤ 1024 ∧ pass s x ∧ pass r x ∧
      20001/20000 * b.F r x < b.F s x := by
  by_contra! same
  obtain ⟨η,hη,hs⟩ := b.save 1024 (by norm_num)
  have aux (n : ℕ) (r : ℕ) (hi : r ∈ sites) (x : ℝ) (ha : pass r x) :
      n * η * tent (8*x) ≤ (418 * (20001/20000)) * b.F r x := by
    induction n generalizing r x with
    | zero =>
      rw [Nat.cast_zero,zero_mul,zero_mul]
      exact mul_nonneg (by norm_num) (b.nn r x ha.pos)
    | succ n ih =>
      have hx := ha.floor
      have hn := b.nn r x ha.pos
      by_cases hu : x ≤ 1024
      case neg =>
        rw [tent_top (by linarith),mul_zero]
        exact mul_nonneg (by norm_num) hn
      obtain ⟨s,si,ha',i1,h1,h0⟩ : ∃ s ∈ sites, pass s x ∧
          child s true ∈ sites ∧ pass (child s true) ((3*x+1)/2) ∧
          ((child s false ∈ sites ∧ pass (child s false) (x/2)) ∨ 8*(x/2) ≤ 2) := by
        by_cases ht : 1/2 < x
        · exact ⟨797162, by decide, middle ht, by decide, up_middle ht,
            Or.inl ⟨by decide, small (by linarith)⟩⟩
        exact ⟨398581, by decide, small hx, by decide, up_small hx, Or.inr (by linarith)⟩
      have h0' : n * η * tent (8*(x/2)) ≤ (418 * (20001/20000)) * b.F (child s false) (x/2) := by
        rcases h0 with h|h
        · exact ih _ h.1 _ h.2
        rw [tent_zero h, mul_zero]
        exact mul_nonneg (by norm_num) (b.nn _ _ (half_pos ha.pos))
      have h1' := ih _ i1 _ h1
      have step := tent_cost (x := 8*x) (by linarith) (by linarith)
      rw [show (3*(8*x)+8)/2 = 8*((3*x+1)/2) by ring,
          show 8*x/2 = 8*(x/2) by ring] at step
      have a := mul_le_mul_of_nonneg_left step
        (show 0 ≤ (n:ℝ) * η by positivity)
      have hc := mul_le_mul_of_nonneg_right price_floor (add_nonneg
        (b.nn (child s true) _ h1.pos) (b.nn (child s false) _ (half_pos ha.pos)))
      have save := hs s x ha'
      rw [ite_eq_left hu] at save
      have high := same s si r hi x hu ha' ha
      have keep := mul_le_mul_of_nonneg_left (tent_bounds (8*x)).2 hη.le
      rw [Nat.cast_succ]
      linarith only [h0',h1',a,hc,save,keep,high]
  have h0 := small (show (1:ℝ)/4 < 3/8 by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt ((418 * (20001/20000)) * b.F 398581 (3/8) / (η * 85))
  rw [div_lt_iff₀ (by positivity)] at hn
  have hb := aux n 398581 (by decide) _ h0
  rw [show (8:ℝ)*(3/8) = 3 by norm_num, tent_mid] at hb
  linarith only [hb,hn]

end Scalar
end
end Collatz.Weights
