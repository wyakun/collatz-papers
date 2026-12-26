module

public import Records.Potential
public import Records.ShortShift
public import Records.Depth

/-! Geometry of a competitor whose gain is large compared with the full bridge. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

open Rees
variable {S j d m r X Z : ℕ} {y z K : ℝ}

def tau := log 3 - log 3 * log 2 / log (5/2)
def rho := (5/2)*(1-slope)

lemma rho_bounds : 0 < rho ∧ rho < 1 := by
  unfold rho
  constructor <;> linarith [slope_bounds.1,slope_bias.2]

lemma log3 : 0 < log 3 := log_pos (by norm_num)

lemma tau_bounds : 0 < tau ∧ tau < log 3 := by
  have h := log3
  have hq : 0 < log (5/2) := log_pos (by norm_num)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold tau
  rw [sub_pos,div_lt_iff₀ hq]
  exact ⟨mul_lt_mul_of_pos_left (log_lt_log (by norm_num) (by norm_num)) h,by
    exact sub_lt_self _ (by positivity)⟩

lemma shift_length (hz : 0 ≤ z) (h : (log 3-tau)*z ≤ (m-(d:ℝ))*log 2) :
    d ≤ m ∧ z*log 3 ≤ (m-(d:ℝ))*log (5/2) := by
  have hq : 0 < log (5/2) := log_pos (by norm_num)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hd := (mul_nonneg (sub_nonneg.mpr tau_bounds.2.le) hz).trans h
  have he := sub_nonneg.mp (nonneg_of_mul_nonneg_left hd h2)
  refine ⟨by exact_mod_cast he,?_⟩
  unfold tau at h
  rw [sub_sub_cancel,div_mul_eq_mul_div,div_le_iff₀ hq] at h
  apply (mul_le_mul_iff_left₀ h2).mp
  linarith only [h]

lemma shift_range (h : z*log 3 ≤ (r:ℝ)*log (5/2)) :
    z ≤ r ∧ exp (z*log 3) ≤ (5/2:ℝ)^r := by
  constructor
  · apply (mul_le_mul_iff_left₀ log3).mp
    exact h.trans (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by norm_num))
      (Nat.cast_nonneg _))
  simpa only [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<5/2)] using exp_le_exp.mpr h

lemma relative_level (hc : oddCount (T^[j] X) m = oddCount Z d) :
    level (bits Z d) d =
    level (bits X (j+m)) (j+m) - level (bits X (j+m)) j + (m-(d:ℝ))*slope := by
  rw [level_last,level_last,count_bits,count_bits,oddCount_add,hc]
  unfold level height
  rw [ones_bits X (Nat.le_add_right j m)]
  push_cast
  ring

lemma rate_level (X S : ℕ) : rate X S = exp (level (bits X S) S*log 3) := by
  rw [rate,← gain_log,walk_eq]; rfl

lemma length_test (hc : oddCount (T^[j] X) m = oddCount Z d)
    (hz : level (bits X (j+m)) j = z) (hz' : 0 ≤ z)
    (hg : rate X (j+m) * exp (-tau*z) ≤ rate Z d) :
    d ≤ m ∧ z*log 3 ≤ (m-(d:ℝ))*log (5/2) := by
  rw [rate_level,rate_level,← exp_add,exp_le_exp,relative_level hc,hz] at hg
  have he : slope * log 3 = log 2 := div_mul_cancel₀ _ log3.ne'
  apply shift_length hz'
  linear_combination hg + ((m:ℝ)-d)*he

lemma shift_ratio (hc : oddCount (T^[j] X) (d+r) = oddCount Z d)
    (hz : level (bits X (j+(d+r))) j = z) :
    rate X (j+(d+r))*2^r = rate Z d * exp (z*log 3) := by
  rw [← hz,← show walk (bits X (j+(d+r))) j =
      level (bits X (j+(d+r))) j * log 3 from walk_eq _ _,
    prefix_rate X _ (Nat.le_add_right _ _), rate_split X j,
    rate_eq (T^[j] X),rate_eq Z,hc,pow_add]
  field_simp

lemma bias_floor {x : Bits d} (he : -(r:ℝ) ≤ level x d)
    (hb : flow 0 x d ≤ gain x * exp ((r:ℝ)*log 3)) :
    Above slope 1 ((r:ℝ)+1) x := by
  intro i hi
  change 0 ≤ (r:ℝ)+1+level x i
  induction hi using Nat.decreasingInduction with
  | self => linarith
  | of_succ i hi ih =>
    rcases input_binary x hi with h|h
    · have h₀ : (x ⟨i,hi⟩).toNat = 0 := by
        rw [input,dite_eq_left hi] at h
        exact_mod_cast h
      simp only [level,height,ones_succ x hi,h₀,add_zero,Nat.cast_add,Nat.cast_one] at ih ⊢
      linarith [slope_bias.1]
    have ht : term x d i ≤ flow 0 x d := by
      rw [flow_expansion x le_rfl,mul_zero,zero_add]
      exact single_le_sum (f := term x d) (fun j _ => mul_nonneg (div_nonneg (input_bounds x j).1
        (by norm_num)) (exp_pos _).le) (mem_range.mpr hi)
    rw [term_log,h,walk_eq] at ht
    have hl : exp (-(level x i*log 3)) ≤ exp (((r:ℝ)+1)*log 3) := by
      rw [add_mul,one_mul,exp_add,exp_log (by norm_num : (0:ℝ)<3)]
      apply (mul_le_mul_iff_right₀ (gain_pos x)).mp
      unfold level
      linarith only [ht,hb]
    rw [exp_le_exp,← neg_mul] at hl
    linarith [(mul_le_mul_iff_left₀ log3).mp hl]

open Exchange

lemma shift_floor (hc : oddCount (T^[j] X) (d+r) = oddCount Z d)
    (hz : level (bits X (j+(d+r))) j = z)
    (hy : 0 ≤ level (bits X (j+(d+r))) (j+(d+r))) (h : z ≤ (r:ℝ))
    (hb : biasTerm Z d ≤ rate X (j+(d+r))/4 + rate Z d/3) :
    Above slope 1 ((r:ℝ)+1) (bits Z d) := by
  apply bias_floor
  · rw [relative_level hc,hz,Nat.cast_add,add_sub_cancel_left]
    linarith only [hy,h,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) slope_bias.1.le]
  have hg := rate_pos Z d
  have he : rate X (j+(d+r)) ≤ rate Z d * exp ((r:ℝ)*log 3) := by
    apply (le_mul_of_one_le_right (rate_pos _ _).le
      (one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 2))).trans
    rw [shift_ratio hc hz]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h log3.le)) hg.le
  have hu : rate Z d ≤ rate Z d * exp ((r:ℝ)*log 3) :=
    le_mul_of_one_le_right hg.le (one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) log3.le))
  change biasTerm Z d ≤ rate Z d * _
  linarith only [he,hu,hb,hg]

def radius (K : ℝ) (r : ℕ) := (K+2)*(5/2)^r

lemma shift_displacement (hK : 0 ≤ K)
    (hc : oddCount (T^[j] X) (d+r) = oddCount Z d)
    (hend : T^[d] Z = T^[j+(d+r)] X)
    (hz : level (bits X (j+(d+r))) j = z)
    (h : exp (z*log 3) ≤ (5/2:ℝ)^r)
    (h₁ : biasTerm X (j+(d+r)) ≤ rate X (j+(d+r))*K)
    (h₂ : biasTerm Z d ≤ rate X (j+(d+r))/4 + rate Z d/3) :
    |((N r:ℤ)*Z-(T^[j] X):ℤ)| ≤ (⌊radius K r⌋₊:ℤ) := by
  let G := rate X (j+(d+r))
  let f := rate Z d
  let U := G*(K+1)+f/3
  have hg : 0 < G := rate_pos _ _
  have hf : 0 < f := rate_pos _ _
  have hx : biasTerm X (j+(d+r)) ≤ U := by
    change _ ≤ G*K at h₁
    unfold U
    linarith
  have hb : biasTerm Z d ≤ U := by
    change _ ≤ G/4 + f/3 at h₂
    unfold U
    linarith [mul_nonneg hg.le hK]
  have hp := paired_window (j := 0) (X := X) (Z := Z) (i := j) (s := d+r)
    (d := d) (a := r) (e := 0) (by simpa using hend) (by simpa using hc)
    (by omega) hx (by simpa using hb)
  simp only [iterate_zero_apply,initialDifference,pow_zero,one_mul] at hp
  have hu : 2^r * U ≤ f * radius K r := by
    have hr : G*2^r = f*exp (z*log 3) := shift_ratio hc hz
    unfold U radius
    have hq : (2:ℝ)^r ≤ (5/2:ℝ)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have he := mul_le_mul_of_nonneg_right h (show 0 ≤ K+1 by linarith)
    have hz' : 0 ≤ f*(5/2:ℝ)^r := by positivity
    linear_combination (K+1)*hr + f*he + f/3*hq + (2/3)*hz'
  have hΔ := (mul_le_mul_iff_right₀ hf).mp (hp.trans hu)
  let δ : ℤ := (N r:ℤ)*Z-T^[j] X
  have hs : (δ.natAbs:ℝ) ≤ radius K r := by
    simpa [δ,N] using hΔ
  have ha := Nat.le_floor hs
  change |δ| ≤ _
  rw [← Int.natCast_natAbs]
  exact_mod_cast ha

end Band

end
end Collatz.B2
