module
public import Crossings.Orbit.Power
public import Crossings.Finite.Laws

/-! The two finite odd-power hypotheses and the arithmetic of their shifts. -/
@[expose] public section
noncomputable section
namespace Crossings.Finite
open Arithmetic Real

/-- Up to r signed products. A zero coefficient leaves a slot empty. -/
def SignedShift (m : ℕ) (P : Finset Pr) (C : ℝ) (r x N : ℕ) : Prop :=
  ∃ (a : Fin r → ℚ) (e : Fin r → Pr → ℕ),
    (∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1) ∧
    (∀ i, ∀ p ∈ P, (e i p:ℝ) ≤ C * N) ∧
    (m:ℚ)^N - (x:ℚ) = ∑ i, a i * ∏ p ∈ P, (p.val:ℚ)^(e i p)

def shiftHyp (m : ℕ) (ρ : ℝ) (P : Finset Pr) (C : ℝ) (r : ℕ) : DateHyp :=
  fun x N => 0 < N ∧ |(x:ℝ) - (m:ℝ)^N| ≤ (m:ℝ)^((1-ρ)*(N:ℝ)) ∧ SignedShift m P C r x N

def boundedHyp (m : ℕ) (C : ℝ) : DateHyp :=
  fun x N => 0 < N ∧ |(x:ℝ) - (m:ℝ)^N| ≤ C

end Crossings.Finite

namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {N J x : ℕ → ℕ} {m : ℕ} {ρ : ℝ}
variable (W : Window U (Finite.size N) J x)

variable {C : ℝ} {P : Finset Pr} {r : ℕ}

theorem sign_small {a : ℕ → ℚ}
    (ha : ∀ᶠ n in (U : Filter ℕ), a n = 0 ∨ a n = 1 ∨ a n = -1) :
    seq U a ∈ W.scale.small := by
  apply (W.scale.mem_small _).mpr
  apply (W.scale.rate_const 0).congr
  filter_upwards [ha] with n hn
  rcases hn with h|h|h <;> simp [heightSeq,h]

theorem shifted_term {a : ℕ → ℚ} {e : Pr → ℕ → ℕ}
    (ha : ∀ᶠ n in (U : Filter ℕ), a n = 0 ∨ a n = 1 ∨ a n = -1)
    (he : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P, (e p n:ℝ) ≤ C * (N n:ℝ)) :
    ∃ z : W.scale.L, z ∈ W.scale.B ∧
      seq U (fun n => a n * ∏ p ∈ P, (p.val:ℚ)^(e p n)) = z.val := by
  let E : Exp := fun p n => e p n
  have h : seq U (prodRat P E) ∈ W.scale.L := by
    rw [seq_prodRat]
    apply W.scale.L.prod_mem
    intro p hp
    apply (W.scale.pwr_iff p _).mpr
    refine ⟨C,?_⟩
    filter_upwards [he] with n hn
    change _ ≤ C * (N n:ℝ)
    simpa [E] using hn p hp
  let y : W.scale.L := ⟨_,h⟩
  let b : W.scale.L := ⟨_,W.scale.small_le (W.sign_small ha)⟩
  have hy : Pure P y.val := ⟨E,rfl⟩
  refine ⟨b*y,W.scale.B.mul_mem (W.small_B (a := b) (W.sign_small ha)) (W.scale.B_pure hy),?_⟩
  apply (seq_eq (g := fun n => a n * prodRat P E n)).mpr
  filter_upwards with n
  simp [prodRat,powRat,E]

theorem signed_base
    (h : ∀ᶠ n in (U : Filter ℕ), Finite.SignedShift m P C r (x n) (N n)) :
    W.power m - W.N 0 ∈ W.scale.B := by
  have ex : ∀ n, Finite.SignedShift m P C r (x n) (N n) →
      ∃ (a : Fin r → ℚ) (e : Fin r → Pr → ℕ),
        (∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1) ∧
        (∀ i, ∀ p ∈ P, (e i p:ℝ) ≤ C * N n) ∧
        (m:ℚ)^N n - (x n:ℚ) = ∑ i, a i * ∏ p ∈ P, (p.val:ℚ)^(e i p) := fun _ b => b
  choose! a e ha he f using ex
  have terms := fun i => W.shifted_term (a := fun n => a n i) (e := fun p n => e n i p)
    (h.mono fun n hn => ha n hn i) (h.mono fun n hn => he n hn i)
  choose z hz eq using terms
  have q : W.power m - W.N 0 = ∑ i, z i := by
    apply Subtype.ext
    rw [← W.power_shift_val]
    have u := seq_eq.mpr (h.mono fun n hn => f n hn)
    rw [u,seq_sum Finset.univ (fun i n => a n i * ∏ p ∈ P, (p.val:ℚ)^(e n i p))]
    simp only [eq]
    exact (map_sum W.scale.L.subtype z Finset.univ).symm
  rw [q]
  exact W.scale.B.sum_mem fun i _ => hz i


end Crossings.Geometry.Window

namespace Crossings.Finite
open Arithmetic Real Geometry Filter

variable {m : ℕ} {C ρ : ℝ} {P : Finset Pr} {r : ℕ}

theorem bits_power (hm : 1 < m) (hC : 1 ≤ C) {x N : ℕ} (hN : 0 < N)
    (h : (x:ℝ) + 1 ≤ C * (m:ℝ)^N) :
    bits x ≤ ((log C + log m)/log 2) * N := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have pm : 0 < (m:ℝ) := by exact_mod_cast zero_lt_one.trans hm
  have n : (1:ℝ) ≤ N := by exact_mod_cast hN
  have a := log_le_log (by positivity) h
  rw [log_mul hc.ne' (by positivity),log_pow] at a
  rw [bits,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  linarith [mul_le_mul_of_nonneg_left n (log_nonneg hC)]

theorem shift_bits (hm : 1 < m) (hr : 0 < ρ) :
    ∃ L : ℝ, ∀ {x N}, shiftHyp m ρ P C r x N → bits x ≤ L * N := by
  refine ⟨(log 3 + log m)/log 2,?_⟩
  intro x N h
  have pm : 1 ≤ (m:ℝ) := by exact_mod_cast hm.le
  have e : (m:ℝ)^((1-ρ)*(N:ℝ)) ≤ (m:ℝ)^N := by
    conv_rhs => rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le pm (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  apply bits_power hm (by norm_num) h.1
  linarith [(le_abs_self _).trans (h.2.1.trans e),one_le_pow₀ pm (n:=N)]

theorem bounded_bits (hm : 1 < m) :
    ∃ L : ℝ, ∀ {x N}, boundedHyp m C x N → bits x ≤ L * N := by
  refine ⟨(log (|C|+2) + log m)/log 2,?_⟩
  intro x N h
  have pm : 1 ≤ (m:ℝ) := by exact_mod_cast hm.le
  apply bits_power hm (by linarith [abs_nonneg C]) h.1
  have le := ((le_abs_self _).trans h.2).trans (le_abs_self C)
  have q : 1 ≤ (m:ℝ)^N := one_le_pow₀ pm
  linarith [mul_le_mul_of_nonneg_left q (abs_nonneg C)]


theorem shift_example {N : ℕ} (hn : 0 < N) :
    shiftHyp 3 (1-log 2/log 3) {two} 1 1 (3^N-2^N) N := by
  have le : 2^N ≤ (3:ℕ)^N := Nat.pow_le_pow_left (by norm_num) N
  refine ⟨hn,?_,fun _ => 1,fun _ _ => N,fun _ => Or.inr (Or.inl rfl),by simp,?_⟩
  · rw [Nat.cast_sub le,Nat.cast_pow,Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    rw [show (3:ℝ)^N - 2^N - 3^N = -2^N by ring,abs_neg,abs_of_pos (by positivity)]
    have e : Real.log 3 * ((1-(1-log 2/log 3))*(N:ℝ)) = log 2 * N := by
      field_simp [log_three_pos.ne']
      ring
    rw [Real.rpow_def_of_pos (by norm_num),e,← Real.rpow_def_of_pos (by norm_num),
      Real.rpow_natCast]
  · rw [Nat.cast_sub le,Nat.cast_pow,Nat.cast_pow]
    simp only [Finset.prod_singleton]
    simp [two]

theorem shift_example_pos : 0 < 1-log 2/log 3 := by
  rw [sub_pos,div_lt_iff₀ log_three_pos,one_mul]
  exact log_lt_log (by norm_num) (by norm_num)

theorem bounded_example {N : ℕ} (hn : 0 < N) : boundedHyp 3 1 (3^N-1) N := by
  refine ⟨hn,?_⟩
  rw [Nat.cast_sub (one_le_pow₀ (by norm_num : 1 ≤ (3:ℕ))),Nat.cast_pow]
  norm_num

variable (law : ∀ {U : Ultrafilter ℕ} {N x : ℕ → ℕ} (W : Window U (size N) N x),
    LimitLaw W W.Shadow W.BClass ∧ W.Exchange)
include law

theorem discount_shift (hm : 1 < m) (odd : Odd m) (hr : 0 < ρ) :
    DiscountLaw (shiftHyp m ρ P C r) := by
  refine ⟨shift_bits hm hr,?_⟩
  intro U N x W h
  obtain ⟨l,ex⟩ := law W
  obtain ⟨init,sav⟩ := W.near_power hm hr (h.mono fun _ a => a.2.1)
  have base := W.signed_base (h.mono fun _ a => a.2.2)
  exact ⟨_,_,_,l,W.power_budget ex hm odd sav base,W.discounted_zero,
    W.power_min hm odd init (full_time W).le⟩

theorem discount_bounded (hm : 1 < m) (odd : Odd m) :
    DiscountLaw (boundedHyp m C) := by
  refine ⟨bounded_bits hm,?_⟩
  intro U N x W h
  obtain ⟨l,ex⟩ := law W
  obtain ⟨init,sav,k⟩ := W.bounded_power hm (h.mono fun _ a => a.2)
  exact ⟨_,_,_,l,W.power_budget ex hm odd sav (W.small_B k),W.discounted_zero,
    W.power_min hm odd init (full_time W).le⟩

end Crossings.Finite
