module

public import Records.TableRows

/-! Only the least representative of each record contributes in a single ternary period. The two minimality assertions are equivalent. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

lemma full_step (hx : X%2=1) (n : ℕ) :
    growth n X * N (time n X+1) = 2*(3:ℝ)^n := by
  rw [actual_growth hx,N,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  field_simp

lemma least_iff (hr : retained n 0 X) :
    X < N (time n X+1) ↔ U^[n] X < 2*3^n := by
  have hg := growth_positive n X
  have he := full_step hr.1 n
  have ha := (path_actual hr.1 n).affine
  constructor
  · intro hx
    by_contra! hy
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hy
    have ho := odd_iter hr.1 n
    have hzo : z%2=1 := by omega
    have hc : U^[n] X ≡ z [MOD 3^n] := by
      rw [hz,Nat.ModEq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod]
    have hi := hr.2.1.trans (table_period hc)
    rw [hz,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at ha
    linarith only [ha,he,hi,table_strict hzo n,mul_lt_mul_of_pos_left
      (Nat.cast_lt (α := ℝ) |>.mpr hx) hg]
  intro hy
  have hy' : (U^[n] X:ℝ) < 2*3^n := by exact_mod_cast hy
  apply Nat.cast_lt (α := ℝ) |>.mp
  apply (mul_lt_mul_iff_right₀ hg).mp
  linarith only [ha,he,hy',(intercept_bounds hr.1 n).1]

def old (n : ℕ) := (active n).attach.image fun Y => (attained Y.property).choose

lemma mem_old_row (hn : 0 < n) :
    X ∈ old n ↔ retained n 0 X ∧ U^[n] X ∈ active n := by
  rw [old,mem_image]
  constructor
  · rintro ⟨Y,_,rfl⟩
    obtain ⟨h₁,h₂⟩ := (attained Y.property).choose_spec
    exact ⟨h₁,by rw [h₂]; exact Y.property⟩
  rintro ⟨hr,hy⟩
  refine ⟨⟨_,hy⟩,mem_attach _ _,?_⟩
  obtain ⟨h₁,h₂⟩ := (attained hy).choose_spec
  exact inject hn h₁ hr h₂

lemma mem_old (hn : 0 < n) :
    X ∈ old n ↔ retained n 0 X ∧ X < N (time n X+1) := by
  rw [mem_old_row hn]
  constructor
  · rintro ⟨hr,hy⟩
    exact ⟨hr,(least_iff hr).mpr (mem_range.mp (mem_filter.mp (mem_filter.mp hy).1).1)⟩
  rintro ⟨hr,hx⟩
  exact ⟨hr,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((least_iff hr).mp hx),
    odd_iter hr.1 n⟩,hr.2.2.1.trans_eq hr.2.1⟩⟩

theorem whole_period (hn : 0 < n) : board n = ∑ X ∈ old n, term n X := by
  rw [active_sum,eq_comm]
  apply sum_bij (fun X _ => U^[n] X)
  · exact fun _ hx => ((mem_old_row hn).mp hx).2
  · exact fun _ hx _ hy => inject hn ((mem_old hn).mp hx).1 ((mem_old hn).mp hy).1
  · intro Y hy
    obtain ⟨X,hx,rfl⟩ := attained hy
    exact ⟨X,(mem_old_row hn).mpr ⟨hx,hy⟩,rfl⟩
  exact fun _ hx => (price_entry ((mem_old hn).mp hx).1).symm

lemma stock_subset (hn : 0 < n) (hl : l ≤ n) (D : ℝ) : stock D n l ⊆ old n := by
  intro X hx
  obtain ⟨_,hr,_,he⟩ := (mem_stock hn hl).mp hx
  exact (mem_old hn).mpr ⟨hr,he⟩

def oldLoss (n : ℕ) := ∑ X ∈ old n, (term n X - term (n+1) X)

theorem partial_loss (hn : 0 < n) (hl : l ≤ n) (D u : ℝ) :
    loss D n l u ≤ oldLoss n := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (stock_subset hn hl D)
    (f := fun X => term n X-term (n+1) X)
    (fun X _ _ => sub_nonneg.mpr (term_prefix hn _ X)))
  rw [sum_sub_distrib,le_sub_iff_add_le]
  exact value_loss D u hn l

end Energy

end
end Collatz.B2
