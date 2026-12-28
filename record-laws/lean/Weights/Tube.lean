module

public import Weights.Charge

/-! Confinement on a deterministic bit-time interval. Every complete square-length block costs a factor of at most one half. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2

def width : ℝ := varBit Rates.slope / 32
lemma width_pos : 0 < width := div_pos (varBit_pos slope_bias) (by norm_num)
lemma width_le : width ≤ 1/32 := div_le_div_of_nonneg_right (varBit_le slope_bias) (by norm_num)

lemma small_window (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    prob Rates.slope (fun w : Bits n => |level w n| ≤ b) ≤
      (2*b+2) * (1/varBit Rates.slope / rt n) := by
  let L := ⌊(n:ℝ)*Rates.slope-b⌋₊
  let s := range (⌊2*b⌋₊+2)
  let A (j : ℕ) (w : Bits n) := count w = j+L
  have hh (w : Bits n) (hw : |level w n| ≤ b) : ∃ j ∈ s, A j w := by
    rw [level_last,abs_le] at hw
    have hl : L ≤ count w := Nat.floor_mono (show (n:ℝ)*Rates.slope-b ≤ count w by linarith)
      |>.trans_eq (Nat.floor_natCast _)
    have ht : ((count w-L:ℕ):ℝ) < (⌊2*b⌋₊:ℝ)+2 := by
      rw [Nat.cast_sub hl]
      have he : (n:ℝ)*Rates.slope-b < (L:ℝ)+1 := Nat.lt_floor_add_one _
      linarith [Nat.lt_floor_add_one (2*b)]
    exact ⟨count w-L,mem_range.mpr (by exact_mod_cast ht),(Nat.sub_add_cancel hl).symm⟩
  have he (i : ℕ) (_ : i ∈ s) : prob Rates.slope (A i) ≤ 1/varBit Rates.slope / rt n :=
    (le_div_iff₀ (rt_pos n)).mpr (atom_upper slope_bias _ _)
  apply (prob_mono slope_bias hh).trans
  apply (flat_union slope_bias s A he).trans
  have hp := varBit_pos slope_bias
  have hr := rt_pos n
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show s.card = _ from card_range _,Nat.cast_add,Nat.cast_ofNat]
  linarith [Nat.floor_le (show 0 ≤ 2*b by positivity)]

def narrow (m : ℕ) (w : Bits (m^2)) := |level w (m^2)| ≤ 2*(width*m)

lemma narrow_cost {m : ℕ} (hm : 1 ≤ width*m) : prob Rates.slope (narrow m) ≤ 1/2 := by
  have h := width_pos
  have hr := rt_pos (m^2)
  have hp := varBit_pos slope_bias
  have ht : (m:ℝ) ≤ rt (m^2) := by
    have he := rt_sq (m^2)
    push_cast at he
    nlinarith
  apply (small_window (m^2) (show 0 ≤ 2*(width*m) by positivity)).trans
  field_simp
  unfold width at *
  nlinarith

def tube {n : ℕ} (m a : ℕ) (w : Bits n) := ∀ j, a ≤ j → j ≤ n → |level w j| ≤ width*m

lemma tube_add {n m a : ℕ} (ha : a ≤ n) (u : Bits n) (v : Bits (m^2))
    (h : tube m a (Fin.append u v)) : tube m a u ∧ narrow m v := by
  constructor
  · intro j hj hn
    rw [← level_left u v hn]
    exact h _ hj (by omega)
  have h₁ := h n ha (by omega)
  have h₂ := h _ (show a ≤ n+m^2 by omega) le_rfl
  rw [level_left u v le_rfl,abs_le] at h₁
  rw [level_right u v le_rfl,abs_le] at h₂
  rw [narrow,abs_le]
  constructor <;> linarith

lemma tube_price {m : ℕ} (hm : 1 ≤ width*m) (a r : ℕ) :
    prob Rates.slope (tube m a (n := a+r*m^2)) ≤ (1/2:ℝ)^r := by
  induction r with
  | zero => rw [pow_zero]; exact prob_le_one slope_bias _
  | succ r ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,pow_succ (1/2:ℝ)]
    apply (prob_blocks slope_bias (tube m a) (narrow m) (tube_add (Nat.le_add_right _ _))).trans
    exact mul_le_mul ih (narrow_cost hm) (prob_nonneg slope_bias _) (by positivity)

def lengthAt (m : ℕ) := 4*m^3
def confined (m : ℕ) := tube m (3*m^3) (n := lengthAt m)

lemma confined_bound {m : ℕ} (hm : 1 ≤ width*m) :
    prob Rates.slope (confined m) ≤ (1/2:ℝ)^m := by
  unfold confined lengthAt
  rw [show 4*m^3 = 3*m^3+m*m^2 by ring]
  exact tube_price hm _ _

end
end Collatz.Weights
