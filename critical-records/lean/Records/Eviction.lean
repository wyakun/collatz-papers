module

public import Records.ShellSum

/-! A fixed free string excludes the next record for all bounded intercepts. The conditional tail makes this a positive fraction of any admissible sample. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

variable {P : Finset ℕ} {R z : ℝ}

structure Trigger (R δ H : ℝ) (p : ℕ) : Prop where
  high : 1 ≤ H
  rare : 2*R*H^(-δ) ≤ 1/2
  long : 8*H < N p
  pos : 0 < p

theorem trigger_exists (hR : 0 < R) (hd : 0 < δ) : ∃ H p, Trigger R δ H p := by
  let t := max 0 (log (4*R)/δ)
  have ht : 0 ≤ t := le_max_left _ _
  have hh := one_le_exp ht
  have he : 4*R ≤ exp (t*δ) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp]
    exact (div_le_iff₀ hd).mp (le_max_right _ _)
  obtain ⟨p,hp⟩ := exists_nat_gt (8*exp t)
  have h₁ : 0 < p := by exact_mod_cast (show (0:ℝ) < p by linarith)
  refine ⟨exp t,p,hh,?_,hp.trans (Nat.cast_lt.mpr Nat.lt_two_pow_self),h₁⟩
  rw [← Real.exp_mul,mul_neg,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith

def zeros (p : ℕ) : Bits p := fun _ => false

lemma no_return (hx : X%2=1) (he : future n p X = zeros p) :
    1+p ≤ time 1 (U^[n] X) := by
  have hy := odd_iter hx n
  have ht := time_ge hy 1
  let i := time 1 (U^[n] X)-1
  have hi : i.succ = time 1 (U^[n] X) := Nat.sub_add_cancel ht
  by_contra! h
  have h₁ := congrFun he ⟨i,by omega⟩
  change decide (T^[i] (T (U^[n] X))%2=1) = false at h₁
  rw [← iterate_succ_apply,hi,odd_at hy] at h₁
  contradiction

lemma Trigger.eliminate (h : Trigger R δ H p) (he : future n p X = zeros p)
    (hh : intercept n X ≤ H) : ¬retained (n+1) 0 X := by
  intro hr
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (no_return hr.1 he)
  have hv := continue_live (by decide : 0 < 1) hr
  rw [ha,append_bits] at hv
  have hu := (live_append.mp hv).1
  rw [append_bits] at hu
  have hf := (live_append.mp hu).2
  rw [first_odd (odd_iter hr.1 n)] at hf
  have hz := hf p h.pos le_rfl
  change 1/4 ≤ flow _ (future n p X) p at hz
  rw [he] at hz
  unfold zeros at hz
  rw [zero_flow,le_div_iff₀ (by positivity)] at hz
  have hl := h.long
  rw [N,Nat.cast_pow,Nat.cast_ofNat] at hl
  linarith only [hh,h.high,hz,hl]

def chosen (P : Finset ℕ) (n p : ℕ) (H : ℝ) :=
  (portion P n (zeros p)).filter fun X => intercept n X ≤ H

theorem Trigger.many (h : Trigger R δ H p) (hp : Law P n p z R δ) :
    z/(3*N p:ℝ) ≤ (chosen P n p H).card := by
  let F := portion P n (zeros p)
  have he : F ⊆ chosen P n p H ∪ above F n H := by
    intro X hx
    rcases le_or_gt (intercept n X) H with hh|hh
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,hh⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,hh⟩))
  have hu := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card he).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu
  have hh := (hp.conditional le_rfl (zeros p) h.high).trans
    (mul_le_mul_of_nonneg_right h.rare (Nat.cast_nonneg _))
  have hl : (F.card:ℝ) ≤ 2*(chosen P n p H).card := by linarith only [hu,hh]
  have hn := N_real p
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl hn.le,(hp.compare le_rfl (zeros p)).1]

end Energy

end
end Collatz.B2
