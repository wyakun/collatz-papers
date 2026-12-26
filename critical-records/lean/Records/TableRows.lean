module

public import Records.EnergyLaw
public import Records.Period

/-! Increments on the odd representatives of a ternary period. Positivity of the previous denominator and uniqueness of the start are proved explicitly. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

variable {g M₀ : ℝ}

def endpoints (n : ℕ) := (range (2*3^n)).filter fun Y => Y%2=1
def active (n : ℕ) := (endpoints n).filter fun Y => table (n-1) Y < table n Y
def increment (n Y : ℕ) := log (((Y:ℝ)-table (n-1) Y)/(Y-table n Y))
def board (n : ℕ) := ∑ Y ∈ endpoints n, increment n Y

lemma table_strict (hy : Y%2=1) (n : ℕ) : table n Y < Y := by
  obtain ⟨x,k,g,_,h⟩ := table_attains hy n
  have hx : (0:ℝ) < x := by exact_mod_cast (show 0 < x by have := h.start_odd; omega)
  linarith only [h.affine,mul_pos h.gain_pos hx]

lemma table_increasing (hy : Y%2=1) (n : ℕ) : table (n-1) Y ≤ table n Y := by
  obtain ⟨x,k,g,hk,h⟩ := table_attains hy (n-1)
  exact h.le_table (by omega)

lemma active_sum (n : ℕ) : board n = ∑ Y ∈ active n, increment n Y := by
  rw [board,active,sum_filter]
  apply sum_congr rfl
  intro Y hy
  split
  · rfl
  rename_i hn
  have ho := (mem_filter.mp hy).2
  have he := le_antisymm (table_increasing ho n) (not_lt.mp hn)
  rw [increment,he,div_self (sub_pos.mpr (table_strict ho n)).ne',log_one]

lemma path_identify (h : Path X Y n g M₀) :
    U^[n] X = Y ∧ growth n X = g ∧ intercept n X = M₀ := by
  obtain ⟨d,hy,hc,hg,hm⟩ := h.encode
  rw [count_bits] at hc
  have hs := time_eq h.start_odd hc (show T^[d] X%2=1 by rw [hy]; exact h.end_odd)
  rw [← (time_data h.start_odd n).1,actual_growth h.start_odd,intercept,biasTerm,hs,
    flow_num,hy,hg,hm]
  exact ⟨rfl,rfl,rfl⟩

lemma attained (ha : Y ∈ active n) : ∃ X, retained n 0 X ∧ U^[n] X = Y := by
  obtain ⟨hy,ht⟩ := mem_filter.mp ha
  obtain ⟨X,k,g,hk,h⟩ := table_attains (mem_filter.mp hy).2 n
  have he : k=n := by
    by_contra hh
    exact (not_le.mpr ht) (h.le_table (show k ≤ n-1 by omega))
  subst k
  obtain ⟨h₀,h₁,h₂⟩ := path_identify h
  refine ⟨X,⟨h.start_odd,?_⟩,h₀⟩
  rw [h₀,h₁,h₂,Record,zero_mul]
  exact ⟨rfl,ht,sub_nonneg.mpr ht.le⟩

lemma inject (hn : 0 < n) (hx : retained n 0 X) (hy : retained n 0 Y)
    (he : U^[n] X=U^[n] Y) : X=Y := by
  have h := path_actual hx.1 n
  have h' := path_actual hy.1 n
  rw [hx.2.1,he] at h
  rw [hy.2.1] at h'
  cases n with
  | zero => omega
  | succ n => exact (h.unique h').1

theorem price_entry (hx : retained n 0 X) : increment n (U^[n] X) = term n X := by
  have hp := growth_positive n X
  have hX : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by have := hx.1; omega)
  have he := (path_actual hx.1 n).affine
  rw [increment,term,margin_eq hx,← hx.2.1,he,add_sub_cancel_right]
  congr 1
  field_simp
  ring

end Energy

end
end Collatz.B2
