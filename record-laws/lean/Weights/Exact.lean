module

public import Weights.Flooring
public import Weights.Clock

/-! The predecessor maxima are exactly dyadic at all the working scales. Rounding a losing candidate never affects the maximum. -/

@[expose] public section

namespace Collatz.Weights

namespace Grid

open B2 Histories Finset Function

noncomputable section

variable {m n x y a : ℕ}

lemma numerator_nat (x k : ℕ) : ∃ v : ℕ, numerator k x = v := by
  induction k with
  | zero => exact ⟨0,by simp [numerator,bias,Histories.gain]⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨3*v+2^dur k x,?_⟩
    rw [numerator_step,hv]
    push_cast
    rfl

lemma table_nat_odd_sharp (hy : y%2 = 1) (hm : 9*n ≤ 4*(m+1)) :
    ∃ v : ℕ, (2:ℝ)^m * table n y = v := by
  induction n with
  | zero => exact ⟨0, by simp [table]⟩
  | succ n ih =>
    rcases (show table n y ≤ table (n+1) y from table_mono hy (Nat.le_succ n)).eq_or_lt with he|hl
    · rw [← he]
      exact ih (by omega)
    have hp := (inc_pos_iff (n := n+1) hy).mpr (sub_pos.mpr hl)
    obtain ⟨x,hw,rfl⟩ := row_exists hy hp
    have hu := Clock.sharp_duration hw
    obtain ⟨v,hv⟩ := numerator_nat x (n+1)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show dur (n+1) x ≤ m by omega)
    refine ⟨2^j*v,?_⟩
    rw [hj,pow_add,mul_comm _ ((2:ℝ)^j),mul_assoc,← hw.2.1,← numerator,hv]
    push_cast
    rfl

theorem table_nat_sharp (hm : 9*n ≤ 4*(m+1)) (y : ℕ) :
    ∃ v : ℕ, (2:ℝ)^m * table n y = v := by
  by_cases hy : y%2 = 1
  · exact table_nat_odd_sharp hy hm
  have ho : (y+3^n)%2=1 := by
    rw [Nat.add_mod,Nat.pow_mod]
    norm_num
    omega
  rw [table_period (show y ≡ y+3^n [MOD 3^n] from (Nat.add_mod_right y _).symm)]
  exact table_nat_odd_sharp ho hm

lemma table_nat_odd (hy : y%2 = 1) (hm : 3*n ≤ m+1) :
    ∃ v : ℕ, (2:ℝ)^m * table n y = v :=
  table_nat_odd_sharp hy (by omega)

theorem table_nat (hm : 3*n ≤ m+1) (y : ℕ) :
    ∃ v : ℕ, (2:ℝ)^m * table n y = v :=
  table_nat_sharp (by omega) y

def floorTable (m : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,y => (range (n+3)).sup fun k =>
    let a := k+1
    if 2^a*y%3 = 1 then (2^m + 3*floorTable m n (((2^a*y-1)/3)%3^n)) / 2^a else 0

lemma pre_eq_floorTable (n y : ℕ) : pre n y = floorTable 44 n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [pre,floorTable]
    simp only [ih,cutoff]

lemma floor_step {v : ℕ} (hv : (v:ℝ) = (2:ℝ)^m * table n (prev y a % 3^n)) (z : ℕ) :
    z ≤ (2^m + 3*v)/2^a ↔ (z:ℝ) ≤ 2^m * up a (table n (prev y a)) := by
  rw [table_period (show prev y a % 3^n ≡ prev y a [MOD 3^n] from Nat.mod_mod _ _)] at hv
  rw [Nat.le_div_iff_mul_le (by positivity),up,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have he : z*2^a ≤ 2^m + 3*v ↔ (z:ℝ)*2^a ≤ 2^m+3*(v:ℝ) := by norm_cast
  rw [he,hv]
  ring_nf

theorem floorTable_exact_sharp (hm : 9*n ≤ 4*(m+1)) (y : ℕ) :
    (floorTable m n y:ℝ) = (2:ℝ)^m * table n y := by
  induction n generalizing y with
  | zero => simp [floorTable,table]
  | succ n ih =>
    have hs (a z : ℕ) := floor_step (y := y) (a := a) (ih (by omega) _) z
    have h₀ : 0 ≤ (2:ℝ)^m * table (n+1) y := mul_nonneg (by positivity) (table_nn _ _)
    let f (k : ℕ) := if 2^(k+1)*y%3 = 1 then
      (2^m + 3*floorTable m n (prev y (k+1)%3^n)) / 2^(k+1) else 0
    have hF : floorTable m (n+1) y = (range (n+3)).sup f := by rw [floorTable]; rfl
    apply le_antisymm
    · obtain ⟨k,hk,hw⟩ := exists_mem_eq_sup _ (nonempty_range_iff.mpr (by omega : n+3 ≠ 0)) f
      rw [hF,hw]
      unfold f
      split
      · rename_i h
        have ha := mem_range.mp hk
        have hb := entry_le (n := n) (a := k+1) (by omega) y
        rw [entry,ite_eq_left (show legal y (k+1) from ⟨by omega,h⟩)] at hb
        exact ((hs _ _).mp le_rfl).trans (mul_le_mul_of_nonneg_left hb (by positivity))
      exact_mod_cast h₀
    obtain ⟨v,hv⟩ := table_nat_sharp hm y
    obtain ⟨a,ha,he⟩ := exists_mem_eq_sup' (nonempty_range_iff.mpr
      (by omega : n+4 ≠ 0)) (entry (table n) y)
    have ht : table (n+1) y = entry (table n) y a := by rw [table,he]
    rw [hv,hF]
    rw [ht,entry] at hv
    split at hv
    · rename_i h
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
      have hk : k ∈ range (n+3) := mem_range.mpr (by have := mem_range.mp ha; omega)
      apply Nat.cast_le.mpr
      apply le_trans _ (le_sup (f := f) hk)
      dsimp only [f]
      rw [ite_eq_left h.2]
      exact (hs _ _).mpr hv.symm.le
    rw [← hv,mul_zero]
    exact Nat.cast_nonneg _

theorem floorTable_exact (hm : 3*n ≤ m+1) (y : ℕ) :
    (floorTable m n y:ℝ) = (2:ℝ)^m * table n y :=
  floorTable_exact_sharp (by omega) y

theorem depth_thirteen (hn : n ≤ 13) (y : ℕ) :
    (floorTable 29 n y:ℝ) = (2:ℝ)^29 * table n y :=
  floorTable_exact_sharp (by omega) y

theorem pre_exact (hn : n ≤ 13) (y : ℕ) :
    (pre n y:ℝ) = (2:ℝ)^44 * table n y := by
  rw [pre_eq_floorTable]
  exact floorTable_exact (by omega) _

theorem replay_exact (hn : n ≤ 13) (y : ℕ) :
    pre n y = 4 * floorTable 42 n y := by
  have h : (pre n y:ℝ) = 4 * (floorTable 42 n y:ℝ) := by
    rw [pre_exact hn, floorTable_exact (by omega)]
    ring
  exact_mod_cast h

end
end Grid
end Collatz.Weights
