module

public import Records.Buckets

/-! Digit spacing and the precision budget in bits. The budget counts the odd terminal parity even when no future bits are requested. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open IntegerWindow
open GapLaw (radius radius_eq radius_pos)
variable {A : Request} {D α c v : ℝ} {S n p b j : ℕ}

structure Request.Valid (A : Request) (α D : ℝ) (n : ℕ) : Prop where
  hz : 0 ≤ A.Z
  hy : 0 < A.Y
  low : ∀ i ∈ A.ds, α*n ≤ (i.b:ℝ)
  high : ∀ S ∈ Band.slots D n, ∀ i ∈ A.ds, (i.b:ℝ)+α*n ≤ S
  gap : A.ds.Pairwise (fun i k => (k.b:ℝ)+α*n ≤ i.b)

def Request.price (A : Request) (p : ℕ) := (K A.h p:ℝ)*N (width A.ds)
def Request.need (A : Request) (n p : ℕ) :=
  (log 3/log 2)*A.h + width A.ds + p +
  max 0 (log 3/log 2*n-log A.Y/log 2)

lemma log2 : 0 < log 2 := log_pos (by norm_num)

lemma Request.price_pos (A : Request) (p : ℕ) : 0 < A.price p :=
  mul_pos (K_real _ _) (N_real _)

lemma Request.price_one (A : Request) (p : ℕ) : 1 ≤ A.price p := by
  unfold Request.price
  exact_mod_cast (show 1 ≤ K A.h p * N (width A.ds) from Nat.mul_pos (K_pos _ _) (N_pos _))

lemma Request.price_log (A : Request) (p : ℕ) :
    log (A.price p) = log 2 * ((log 3/log 2)*A.h + width A.ds + p) := by
  have hh := log2
  simp only [Request.price,K,M,N,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  field_simp
  ring

lemma Request.need_le (A : Request) (n p : ℕ) :
    log (A.price p) ≤ log 2 * A.need n p ∧
    log (A.price p) + n*log 3 - log A.Y ≤ log 2 * A.need n p := by
  let t := log 3/log 2*n-log A.Y/log 2
  have he : log 2*t=(n:ℝ)*log 3-log A.Y := by
    have := log2
    unfold t
    field_simp
  rw [Request.need,Request.price_log,mul_add (log 2) _ (max 0 _)]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg log2.le (le_max_left _ _))
  have := mul_le_mul_of_nonneg_left (le_max_right 0 t) log2.le
  unfold t at *
  linarith

lemma Request.need_mono (A : Request) (n : ℕ) : Monotone (A.need n) := by
  intro i j h
  unfold Request.need
  gcongr

lemma lengths (hv : v ≤ 1) (hn : A.need n p ≤ v*n) :
    A.h ≤ n ∧ p ≤ n := by
  have hu := hn.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hv)
  have hρ : 1 ≤ log 3/log 2 :=
    (one_le_div log2).mpr (log_le_log (by norm_num) (by norm_num))
  have hh := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (α := ℝ) A.h)
  have hp := le_max_left 0 (log 3/log 2*n-log A.Y/log 2)
  unfold Request.need at hu
  exact ⟨by exact_mod_cast (show (A.h:ℝ) ≤ n by linarith),
    by exact_mod_cast (show (p:ℝ) ≤ n by linarith)⟩

def fee (c : ℝ) (n : ℕ) := 1/radius c n

lemma fee_pos (c : ℝ) (n : ℕ) : 0 < fee c n := div_pos one_pos (radius_pos _ _)

lemma fee_eq (c : ℝ) (n : ℕ) : fee c n = exp (-(log 2*(c*n))) := by
  rw [fee,radius_eq,rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_neg,one_div]

lemma precision (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Request) (p : ℕ), 0 < A.Y →
      A.need n p ≤ c/2*n →
      fee c n*A.price p ≤ Scale.unit n ∧
      fee c n*A.price p*3^n ≤ Scale.unit n*A.Y := by
  have h := (Scale.poly_const (show (0:ℝ) ≤ 1 from zero_le_one)).fast
    (mul_pos log2 (show 0 < c/2 by positivity)) 0
  filter_upwards [h] with n h
  simp only [pow_zero,div_one,one_mul] at h
  intro A p hy hp
  have ⟨h₁,h₂⟩ := A.need_le n p
  have h₃ := mul_le_mul_of_nonneg_left hp log2.le
  rw [fee_eq]
  constructor
  · apply le_trans _ h
    rw [← exp_log (A.price_pos p),← exp_add,exp_le_exp]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right h hy.le)
  have he : (3:ℝ)^n=exp (n*log 3) := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3)]
  rw [he,← exp_log (A.price_pos p),← exp_log hy,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith

lemma Request.Valid.before (h : A.Valid α D n) (hα : 0 < α) (hs : S ∈ Band.slots D n) :
    ∀ i ∈ A.ds, i.b ≤ S := by
  intro i hi
  exact_mod_cast (le_add_of_nonneg_right (mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n))).trans (h.high S hs i hi)

end Starts

end
end Collatz.B2
