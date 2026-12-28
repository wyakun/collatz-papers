module
public import Crossings.Orbit.States

/-! Absorption of the target integer in the uniform norm estimate of §5.1. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic.Scale
open Filter External Real Geometry

variable {U : Ultrafilter ℕ} (s : Scale U)

theorem integral_target {z : s.L} {b : ℕ → ℤ}
    (hz : seq U (fun n => (b n:ℚ)) = z.val) :
    z ∈ s.O ∧ ∀ p, 0 ≤ s.w (some p) z := by
  have h := s.h_spec' (x := z) hz
  have g := s.w_spec' none (x := z) hz
  have e := g.unique (h.congr (y := fun n => lv none ((b n):ℚ))
    (Eventually.of_forall fun n => by rw [heightSeq,ht_int]; simp [lv,localAbs]))
  have a : s.E {none} z = 0 := by
    rw [E,Finset.sum_singleton,e,max_eq_left (s.h_nonneg _),sub_self]
  refine ⟨(s.mem_O _).mpr (le_antisymm ((s.e_le_E _ _).trans_eq a) (s.e_nonneg _)),?_⟩
  intro p
  apply neg_nonpos.mp
  exact (s.w_spec' (some p) (x := z) hz).le (s.rate_const 0)
    (Eventually.of_forall fun n => lv_int _ _)

private theorem real_bound {P M b f A : ℝ} (hP : |P| ≤ A) (hM : |M| ≤ A)
    (hf : f ≤ (2:ℝ)⁻¹) (h : |P-b| ≤ f * max |b| |M|) :
    max |b| |M| ≤ 2 * A := by
  have ha := (abs_nonneg M).trans hM
  rcases le_total |b| |M| with l|l
  · rw [max_eq_right l]
    linarith
  rw [max_eq_left l] at h ⊢
  have t := h.trans (mul_le_mul_of_nonneg_right hf (abs_nonneg _))
  have a : |b| ≤ |P-b| + |P| := by
    rw [abs_sub_comm]
    simpa only [sub_add_cancel] using abs_add_le (b-P) P
  linarith

private theorem le_exp_lv (q : ℚ) : |(q:ℝ)| ≤ exp (lv none q) := by
  by_cases h : q = 0
  · simp [h]
  rw [lv,exp_log (la_pos _ h)]
  exact le_rfl

/-- A failed real-place lower bound makes the integer itself admissible.
The m term may vanish, and a vanishing residual needs no logarithm. -/
theorem absorb {p m : s.L} {P M : ℕ → ℚ} {b : ℕ → ℤ} {l ε : ℝ}
    (hp : seq U P = p.val) (hm : seq U M = m.val) (hl : l < 0)
    (lp : l ≤ s.w none p) (lm : l ≤ s.w none m) (he : 0 < ε)
    (bound : ∀ᶠ n in (U : Filter ℕ),
      |(P n:ℝ) - (b n:ℝ)| ≤ exp (-ε * s.H n) * max |(b n:ℝ)| |(M n:ℝ)|) :
    ∃ z : s.L, seq U (fun n => (b n:ℚ)) = z.val ∧ z ∈ s.O ∧
      0 ≤ s.w v2 z ∧ l < s.w none (z - p) := by
  let A := fun n => max 0 (max (lv none (P n)) (lv none (M n)))
  let B := fun n => log 2 + A n
  let r := max 0 (max (-s.w none p) (-s.w none m))
  have rate : s.Rate B r := by
    have h := (s.rate_const (log 2)).add ((s.rate_const 0).max
      ((s.w_spec' none (x := p) hp).max (s.w_spec' none (x := m) hm)))
    rwa [zero_add] at h
  have cap : r ≤ -l := max_le (neg_nonneg.mpr hl.le) (max_le (neg_le_neg lp) (neg_le_neg lm))
  have both : ∀ᶠ n in (U : Filter ℕ), max |(b n:ℝ)| |(M n:ℝ)| ≤ exp (B n) := by
    filter_upwards [bound,(s.rate_const (log 2)).upper he] with n hn en
    have fac : exp (-ε * s.H n) ≤ (2:ℝ)⁻¹ := by
      rw [neg_mul,exp_neg,inv_le_inv₀ (exp_pos _) (by norm_num)]
      exact (exp_log (by norm_num : (0:ℝ) < 2)).ge.trans (exp_le_exp.mpr en.le)
    have hP : |(P n:ℝ)| ≤ exp (A n) := (le_exp_lv _).trans
      (exp_le_exp.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    have hM : |(M n:ℝ)| ≤ exp (A n) := (le_exp_lv _).trans
      (exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    rw [show B n = log 2 + A n from rfl,exp_add,exp_log (by norm_num)]
    exact real_bound hP hM fac hn
  have mem : seq U (fun n => (b n:ℚ)) ∈ s.L := by
    apply (s.mem_L _).mpr
    apply rate.bdd.mono
    filter_upwards [both] with n hn
    rw [heightSeq,ht_int]
    by_cases e : (b n:ℝ) = 0
    · rw [e,abs_zero,log_zero]
      exact add_nonneg log_two_pos.le (le_max_left _ _)
    have a := log_le_log (abs_pos.mpr e) ((le_max_left _ _).trans hn)
    rwa [log_exp] at a
  let z : s.L := ⟨_,mem⟩
  have hz : seq U (fun n => (b n:ℚ)) = z.val := rfl
  obtain ⟨ho,hw⟩ := s.integral_target hz
  refine ⟨z,hz,ho,hw two,?_⟩
  by_cases d : z - p = 0
  · rw [d,s.w_zero]
    exact hl
  have e : seq U (fun n => (b n:ℚ) - P n) = (z-p).val := by
    change seq U (fun n => (b n:ℚ)) - seq U P = _
    rw [hz,hp]
    rfl
  have ne := seq_nz.mp (e.trans_ne (fun h => d (Subtype.ext h)))
  have g := (s.w_spec' none (x := z-p) e).le ((s.rate_self.mul (-ε)).add rate) (by
    filter_upwards [ne,bound,both] with n nu hn ht
    have k := hn.trans (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
    have h : localAbs none ((b n:ℚ) - P n) ≤ exp (-ε * s.H n + B n) := by
      rw [exp_add]
      simpa only [localAbs,Rat.cast_sub,Rat.cast_intCast,abs_sub_comm] using k
    have a := log_le_log (la_pos _ nu) h
    rw [log_exp] at a
    exact a)
  linarith

end Crossings.Arithmetic.Scale
