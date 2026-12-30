module

public import Energy.Front.Moment

@[expose] public section

/-! A uniform pointwise bound up to any depth with bounded first moments. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

namespace Evolution
variable (e : Evolution)

-- Choose the central interval of length rad n / 128. The pointwise
-- induction uses 65536 K, whereas the estimate below needs only
-- 2048 K. This gain absorbs the fixed factors in point_of_square.
lemma small_mass {n : ℕ} {K : ℝ} (hk : 1 ≤ K) (hg : geom e.w ≤ K)
    (hr : 128 ≤ rad n) (hm : ∀ x, e.moment n x ≤ K)
    (hp : ∀ x, e.f n x ≤ 65536*K/rad n^2) (x : ℝ) :
    e.mass n x ≤ 2048*K/rad n := by
  have hK : 0 ≤ K := zero_le_one.trans hk
  have hs := rad_pos n
  apply (e.mass_split hp (by positivity : 0 < rad n/128) x).trans
  have h₁ : e.moment n x / (rad n/128) ≤ 128*K/rad n := by
    exact (div_le_div_of_nonneg_right (hm x) (by positivity : 0 ≤ rad n/128)).trans_eq
      (by field_simp)
  have h₂ : (rad n/128+1)*(65536*K/rad n^2) ≤ 1024*K/rad n := by
    apply (mul_le_mul_of_nonneg_right (show rad n/128+1 ≤ rad n/64 by linarith)
      (by positivity : 0 ≤ 65536*K/rad n^2)).trans_eq
    field_simp
    ring
  have h₃ : geom e.w / rad n^3 ≤ K/rad n :=
    (div_le_div_of_nonneg_right hg (by positivity : 0 ≤ rad n^3)).trans
      (div_le_div_of_nonneg_left hK hs (le_self_pow₀ (rad_one n) (by norm_num)))
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hK]) hs.le

lemma fourth_invert {K s t y d : ℝ} (hk : 0 < K) (hs : 0 < s) (ht : 0 < t)
    (h1 : t^2 ≤ 2*s^2) (h2 : t^2 ≤ 3*d)
    (he : d * y^4 ≤ 16*(65536*K/s^2 * (2048*K/s))^2) : y ≤ 65536*K/t^2 := by
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 3
  rw [mul_pow,← pow_mul,← pow_mul] at h3
  have hz : t^6 ≤ 8*s^6 := by norm_num at h3;exact h3
  have hv := (mul_le_mul_of_nonneg_right h2 (show 0 ≤ y^4 by positivity)).trans
    (show 3*d*y^4 ≤ 3*(16*(65536*K/s^2 * (2048*K/s))^2) by linarith only [he])
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  apply hv.trans
  field_simp
  linarith only [hz,pow_pos hs 6]

theorem point_bound {K : ℝ} (hk : 1 ≤ K) (hg : geom e.w ≤ K)
    (n : ℕ) (hm : ∀ i ≤ n, ∀ x, e.moment i x ≤ K) (x : ℝ) :
    e.f n x ≤ 65536*K/rad n^2 := by
  have hK : 0 < K := zero_lt_one.trans_le hk
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    let k := n/2
    have hd : n ≤ k+k+1 := by unfold k;omega
    have h1 : rad n^2 ≤ 2*rad k^2 := by
      rw [rad_sq,rad_sq]
      have h := Nat.cast_le (α := ℝ) |>.mpr hd
      push_cast at h
      linarith only [h]
    have ht := rad_pos n
    have hs := rad_pos k
    rcases le_or_gt (rad k) 128 with h|h
    · apply (e.bound n x).trans
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [h1,h,hk,hs]
    have hn : 0 < n := by
      by_contra! hn
      have he : k = 0 := by unfold k;omega
      rw [he,rad_zero] at h
      norm_num at h
    have hl : k < n := by unfold k;omega
    have hp := ih k hl (fun i hi => hm i (hi.trans hl.le))
    have hu := e.small_mass hk hg h.le (hm k hl.le) hp
    have hh (y : ℝ) := (e.square_bound hp y).trans
      (mul_le_mul_of_nonneg_left (hu y) (by positivity))
    have h2 : rad n^2 ≤ 3*((n:ℝ)-k) := by
      rw [rad_sq]
      have h3 : k+k ≤ n := by unfold k;omega
      have hv : (k:ℝ)+k ≤ n := by exact_mod_cast h3
      have hw : (k:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hl
      linarith
    exact fourth_invert hK hs ht h1 h2 ((e.point_of_square hl.le x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (e.square_pos _ _) (hh _) 2) (by norm_num)))

end Evolution

end
end Energy.Front

/-! Closing the first-moment estimate using a summable product bound. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

namespace Evolution
variable (e : Evolution)

def allowance := 3/(2*e.w)*131074 + e.leakage

def errors (n : ℕ) := e.allowance / rad n^3

def budget (n : ℕ) := (1 + geom e.w + e.start) * exp (∑ k ∈ range n, e.errors k)

lemma allowance_pos : 0 < e.allowance := by
  have := e.hw
  exact add_pos (by positivity) e.leakage_pos

lemma errors_pos (n : ℕ) : 0 < e.errors n :=
  div_pos e.allowance_pos (pow_pos (rad_pos n) _)

lemma errors_sum : Summable e.errors := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))
  apply (h.mul_left e.allowance).congr
  intro k
  rw [errors,rad,sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity),
    show (1/2:ℝ)*((3:ℕ):ℝ)=3/2 by norm_num]
  push_cast
  ring

lemma budget_mono : Monotone e.budget := by
  apply monotone_nat_of_le_succ
  intro n
  have hm := e.start_pos
  have hg := geom_pos e.hw
  rw [budget,budget,sum_range_succ]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (le_add_of_nonneg_right (e.errors_pos n).le)) (by positivity)

lemma budget_base (n : ℕ) : 1 + geom e.w + e.start ≤ e.budget n := by
  simpa only [budget,range_zero,sum_empty,exp_zero,mul_one] using
    e.budget_mono (Nat.zero_le n)

lemma full_mass {n : ℕ} {K : ℝ} (hk : 1 ≤ K) (hg : geom e.w ≤ K)
    (hm : ∀ i ≤ n, ∀ x, e.moment i x ≤ K) (x : ℝ) :
    e.mass n x ≤ 131074*K/rad n := by
  have hs := rad_pos n
  have h0 : 0 ≤ K := zero_le_one.trans hk
  apply (e.mass_split (e.point_bound hk hg n hm) hs x).trans
  have h₁ := div_le_div_of_nonneg_right (hm n le_rfl x) hs.le
  have h₂ : (rad n+1)*(65536*K/rad n^2) ≤ 131072*K/rad n := by
    apply (mul_le_mul_of_nonneg_right (show rad n+1 ≤ 2*rad n by linarith [rad_one n])
      (by positivity : 0 ≤ 65536*K/rad n^2)).trans_eq
    field_simp
    ring
  have h₃ : geom e.w / rad n^3 ≤ K/rad n :=
    (div_le_div_of_nonneg_right hg (by positivity : 0 ≤ rad n^3)).trans
      (div_le_div_of_nonneg_left h0 hs (le_self_pow₀ (rad_one n) (by norm_num)))
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans_eq
  ring

theorem moments (n : ℕ) (i : ℕ) (hi : i ≤ n) (x : ℝ) :
    e.moment i x ≤ e.budget n := by
  induction n generalizing i x with
  | zero =>
    have hz : i = 0 := by omega
    rw [hz]
    linarith only [e.start_bound x,e.budget_base 0,geom_pos e.hw]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl|h
    · have hg := geom_pos e.hw
      have hs := e.start_pos
      have h1 : 1 ≤ e.budget n := by linarith only [hg,hs,e.budget_base n]
      have h2 : geom e.w ≤ e.budget n := by linarith only [hs,e.budget_base n]
      have hm := e.full_mass h1 h2 ih (x+e.c)
      have ht := mul_le_mul (e.top_gap n) hm (e.mass_pos _ _)
        (show 0 ≤ 3/(2*e.w) / rad n^2 by
          have := e.hw
          positivity)
      have hp := rad_pos n
      have hl : e.leakage / rad (n+1)^3 ≤ e.leakage * e.budget n / rad n^3 := by
        apply (div_le_div_of_nonneg_left e.leakage_pos.le (by positivity)
          (pow_le_pow_left₀ hp.le (rad_le n.le_succ) 3)).trans
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right e.leakage_pos.le h1)
          (by positivity)
      apply (e.moment_step n x).trans
      apply (add_le_add (add_le_add (ih n le_rfl _) ht) hl).trans
      calc
        _ = e.budget n * (e.errors n + 1) := by rw [errors,allowance];ring
        _ ≤ e.budget n * exp (e.errors n) :=
          mul_le_mul_of_nonneg_left (add_one_le_exp _) (zero_le_one.trans h1)
        _ = _ := by rw [budget,budget,sum_range_succ,exp_add,mul_assoc]
    exact (ih i (Nat.le_of_lt_succ h) x).trans (e.budget_mono n.le_succ)

theorem flat :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n x, e.f n x ≤ A / (n+1:ℝ) := by
  let K := (1 + geom e.w + e.start) * exp (∑' n, e.errors n)
  have hm := e.start_pos
  have hg := geom_pos e.hw
  have hk (n : ℕ) : e.budget n ≤ K :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (e.errors_sum.sum_le_tsum (range n) (fun k _ => (e.errors_pos k).le))) (by positivity)
  have h0 : 1 + geom e.w + e.start ≤ K := (e.budget_base 0).trans (hk 0)
  refine ⟨65536*K,by linarith,fun n x => ?_⟩
  rw [← rad_sq]
  exact e.point_bound (K := K) (by linarith) (by linarith) n
    (fun i hi v => (e.moments n i hi v).trans (hk n)) x

end Evolution

end
end Energy.Front
