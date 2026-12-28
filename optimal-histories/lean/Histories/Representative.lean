module

public import Histories.ClockBound
public import Histories.Sparse

/-! A winning start lies in the displayed ternary period exactly when it lies in the least dyadic period for its duration. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

theorem least_iff (ho : x%2=1) (n : ℕ) :
    U^[n] x < 2*3^n ↔ x < 2^(dur n x+1) := by
  have h := gain_pos n x
  have he : gain n x * 2^(dur n x+1) = 2*3^n := by rw [gain,pow_succ]; field_simp
  have ha := (actual ho n).affine
  have hi := (actual ho n).intercept.1
  have hs := (actual ho n).le_table (le_refl n)
  constructor
  · intro hu
    have hu' : (U^[n] x:ℝ) < 2*3^n := by exact_mod_cast hu
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    apply (mul_lt_mul_iff_right₀ h).mp
    linarith only [ha,hi,hu',he]
  intro hx
  have hx' : gain n x * x < 2*3^n := by
    rw [← he]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hx) h
  by_contra! hu
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hu
  have ho := odd_iter ho n
  have hzo : z%2=1 := by omega
  have hc : U^[n] x ≡ z [MOD 3^n] := by
    rw [hz,Nat.ModEq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
  rw [table_period hc] at hs
  rw [hz,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at ha
  linarith only [ha,hs,table_lt hzo n,hx']

theorem least_period (hw : Win n x) : x ∈ labels n ↔ x < 2^(dur n x+1) := by
  rw [mem_labels,and_iff_right hw,least_iff hw.1]

def margin (n x : ℕ) :=
  if Win n x then jump n (U^[n] x) / gain n x else 0

lemma margin_bounds (hw : Win n x) : 0 < margin n x ∧ margin n x ≤ 1/3 := by
  rw [margin,ite_eq_left hw]
  refine ⟨div_pos ((inc_pos_iff (odd_iter hw.1 _)).mp hw.pos) (gain_pos _ _),?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.depth.ne'
  rw [div_le_iff₀ (gain_pos _ _),jump,Nat.succ_sub_one,← hw.2.1]
  linarith only [margin_le (actual hw.1 (k+1))]

theorem record_score (n x : ℕ) : score n x = log (1 + margin n x / x) := by
  by_cases hw : Win n x
  · rw [hw.score_eq,inc_eq (odd_iter hw.1 _),margin,ite_eq_left hw,div_div,
      ← residual_eq hw,jump]
    congr 1
    have ht := sub_pos.mpr (table_lt (odd_iter hw.1 n) n)
    field_simp
    ring
  simp [score,margin,hw]

theorem margin_anti (hn : 0 < n) (k x : ℕ) : margin (n+k) x ≤ margin n x := by
  by_cases hw : Win (n+k) x
  · have h := score_anti hn k x
    rw [record_score,record_score] at h
    have hx := real_pos hw.1
    have h₁ := (margin_bounds hw).1
    have h₂ := (margin_bounds (hw.prefix hn)).1
    rwa [log_le_log_iff (by positivity) (by positivity),add_le_add_iff_left,
      div_le_div_iff_of_pos_right hx] at h
  rw [margin,ite_eq_right hw]
  by_cases h : Win n x
  · exact (margin_bounds h).1.le
  simp [margin,h]

theorem dyadic_mean (n : ℕ) :
    meanJump n = ∑ x ∈ labels n, margin n x / 2^dur n x := by
  rw [meanJump,reindex,Finset.sum_div]
  apply sum_congr rfl
  intro x hx
  rw [margin,ite_eq_left (mem_labels.mp hx).1,gain]
  field_simp

end
end Collatz.Histories
