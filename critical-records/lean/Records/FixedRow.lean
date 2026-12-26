module

public import Records.OldStarts

/-! The row contributed by the fixed orbit and its separation from the linearly many shells used in the lower bound. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

lemma path_ratio {g z : ℝ} (h : Path X Y n g z) : (3/4:ℝ)^n*Y ≤ g*X := by
  induction h with
  | nil => simp
  | @snoc Z Y k a g m h _ _ he ih =>
    have hz : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by have := h.end_odd; omega)
    have he' : (2:ℝ)^a * Y = 3*Z+1 := by exact_mod_cast he
    have h₁ : (3:ℝ)/4 * (2^a * Y) ≤ 3*Z := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ (3/4)^k by positivity)
    rw [scale,pow_succ]
    field_simp
    linarith only [h₂,ih]

lemma fixed_path (n : ℕ) : Path 1 1 n ((3/4)^n) (1-(3/4)^n) := by
  induction n with
  | zero => simpa using Path.nil 1 rfl
  | succ n ih =>
    convert ih.snoc (y := 1) (a := 2) rfl (by decide) (by decide) using 1
    · unfold scale; ring
    unfold up; ring

lemma table_at_one (n : ℕ) : table n 1 = 1-(3/4)^n := by
  apply le_antisymm _ ((fixed_path n).le_table le_rfl)
  obtain ⟨X,k,g,hk,h⟩ := table_attains (y := 1) rfl n
  have hm : (3/4:ℝ)^n ≤ (3/4)^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  have hh := path_ratio h
  have he := h.affine
  rw [Nat.cast_one,mul_one] at hh
  rw [Nat.cast_one] at he
  linarith only [hh,he,hm]

lemma fixed_record (hn : 0 < n) : retained n 0 1 ∧ U^[n] 1 = 1 := by
  obtain ⟨hy,hg,hm⟩ := path_identify (fixed_path n)
  refine ⟨⟨rfl,?_⟩,hy⟩
  rw [hy,hm,Record,table_at_one,table_at_one,zero_mul]
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ]
    have hh : (0:ℝ) < (3/4)^n := by positivity
    exact ⟨rfl,by linarith,by linarith⟩

lemma fixed_value (hn : 0 < n) : term n 1 = log (4/3) := by
  obtain ⟨hr,he⟩ := fixed_record hn
  rw [← price_entry hr,he,increment,table_at_one,table_at_one,Nat.cast_one]
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ,sub_sub_cancel,sub_sub_cancel]
    congr 1
    field_simp

lemma omit_fixed (hn : 0 < n) (hl : 2*l ≤ n) (D : ℝ) : 1 ∉ stock D n l := by
  intro hx
  obtain ⟨_,hr,hh,_⟩ := (mem_stock hn (show l ≤ n by omega)).mp hx
  have he := time_ge hr.1 n
  have hs : time n 1-l < side (time n 1) l := Nat.lt_two_pow_self
  omega

theorem board_lower (hn : 0 < n) (hl : 2*l ≤ n) (D : ℝ) :
    log (4/3) + value D n l ≤ board n := by
  have hr : 1 ∈ old n :=
    (mem_old hn).mpr ⟨(fixed_record hn).1,
      lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self⟩
  have hs : insert 1 (stock D n l) ⊆ old n :=
    insert_subset hr (stock_subset hn (by omega) D)
  rw [whole_period hn,← fixed_value hn,value,← sum_insert (omit_fixed hn hl D)]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => term_nn _ _)

end Energy

end
end Collatz.B2
