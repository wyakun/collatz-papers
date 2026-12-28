module
public import Crossings.Orbit.Discount
public import Crossings.Finite.Testing

/-! Near-power starts on the N scale, also for windows of length other than N. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {N J x : ℕ → ℕ} {m : ℕ} {ρ : ℝ}
variable (W : Window U (Finite.size N) J x)

/-- Fixed positive bases use only a fixed finite prime set. -/
theorem pure_nat_pow (U : Ultrafilter ℕ) (N : ℕ → ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ P, Pure P (seq U fun n => (m:ℚ)^N n) := by
  induction m using Nat.recOnMul with
  | zero => exact (lt_irrefl _ hm).elim
  | one => exact ⟨∅,by simp only [Nat.cast_one,one_pow]; exact pure_one U ∅⟩
  | prime p hp =>
    let q : Pr := ⟨p,hp⟩
    have h := pure_pwr U (P := {q}) (p := q) (by simp) (fun n => N n)
    simpa [pwr,powRat,q] using (show ∃ P, Pure P (pwr U q (fun n => N n)) from ⟨_,h⟩)
  | mul a b ha hb =>
    have u : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
    have v : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
    obtain ⟨P,hP⟩ := ha u
    obtain ⟨R,hR⟩ := hb v
    refine ⟨P ∪ R,?_⟩
    have t := (hP.mono (Finset.subset_union_left (s₂ := R))).mul
      (hR.mono (Finset.subset_union_right (s₁ := P)))
    simp only [Nat.cast_mul,mul_pow]
    exact t

def power (m : ℕ) : W.scale.L := by
  refine ⟨seq U (fun n => (m:ℚ)^N n),(W.scale.mem_L _).mpr ?_⟩
  refine ⟨log m,Eventually.of_forall fun n => ?_⟩
  rw [heightSeq,ht_pow,ht_nat,mul_comm]
  exact le_rfl

theorem power_val (m : ℕ) : seq U (fun n => (m:ℚ)^N n) = (W.power m).val := rfl

theorem power_nat (m : ℕ) : seq U (fun n => ((m^N n : ℕ) : ℚ)) = (W.power m).val := by
  simpa only [Nat.cast_pow] using W.power_val m

theorem power_pure (hm : 0 < m) : ∃ P, Pure P (W.power m).val :=
  pure_nat_pow U N hm

theorem power_ne (hm : 0 < m) : W.power m ≠ 0 := by
  obtain ⟨_,h⟩ := W.power_pure hm
  exact fun e => h.nz (congrArg Subtype.val e)

theorem power_inf (m : ℕ) : W.scale.w none (W.power m) = -log m := by
  rw [W.scale.w_inf_nat (a := fun n => m^N n) (W.power_nat m)]
  apply congrArg Neg.neg
  have h := W.scale.h_spec' (x := W.power m) (W.power_val m)
  have g := W.scale.rate_self.mul (log m)
  rw [mul_one] at g
  refine h.unique (g.congr (Eventually.of_forall fun n => ?_))
  rw [heightSeq,ht_pow,ht_nat,mul_comm]
  rfl

theorem power_two (hm : Odd m) : W.scale.w v2 (W.power m) = 0 :=
  W.odd_weight (y := fun n => m^N n) (W.power_nat m) (Eventually.of_forall fun _ => hm.pow)

theorem power_shift_val (m : ℕ) :
    seq U (fun n => (m:ℚ)^N n - (x n:ℚ)) = (W.power m - W.N 0).val := by
  change seq U (fun n => (m:ℚ)^N n) - seq U (fun n => (x n:ℚ)) = _
  rw [W.power_val,W.N0]
  rfl

theorem power_shift_of_inf (hm : 0 < m)
    (err : W.power m - W.N 0 ≠ 0 → -log m < W.scale.w none (W.power m - W.N 0)) :
    W.p 0 = log m ∧ W.Saving 0 (W.power m - W.N 0) := by
  let c := W.power m - W.N 0
  have nz := W.power_ne hm
  have n := W.N_ne 0
  have inf := W.power_inf m
  have y := W.N_inf (i := 0) (Eventually.of_forall fun _ => Nat.zero_le _) (W.lim_const 0)
  have co : c ∈ W.scale.O := W.scale.O.sub_mem
    (W.scale.nat_integral (a := fun n => m^N n) (W.power_nat m)) (W.N_int _)
  by_cases h : c = 0
  · have e := sub_eq_zero.mp h
    rw [e,y] at inf
    exact ⟨neg_injective inf,co,fun g => False.elim (g h)⟩
  have tiny := err h
  have e : W.N 0 + c = W.power m := by unfold c; ring
  have f : W.power m + -c = W.N 0 := by unfold c; ring
  have u := W.scale.w_add none n h (e.trans_ne nz)
  have v := W.scale.w_add none nz (neg_ne_zero.mpr h) (f.trans_ne n)
  rw [e,inf,y] at u
  rw [f,inf,y,W.scale.w_neg,min_eq_left tiny.le] at v
  have eq := le_antisymm ((min_le_iff.mp u).resolve_right tiny.not_ge) v
  exact ⟨neg_injective eq,co,fun _ => eq.trans_lt tiny⟩

/-- The initial normalized height and the strict archimedean
inequality follow from any exponentially small relative shift. -/
theorem near_power (hm : 1 < m) (hr : 0 < ρ)
    (near : ∀ᶠ n in (U : Filter ℕ), |(x n:ℝ) - (m:ℝ)^N n| ≤ (m:ℝ)^((1-ρ)*(N n:ℝ))) :
    W.p 0 = log m ∧ W.Saving 0 (W.power m - W.N 0) := by
  apply W.power_shift_of_inf (zero_lt_one.trans hm)
  intro h
  let c := W.power m - W.N 0
  have a := W.scale.w_spec' none (x := c) (W.power_shift_val m)
  have b := W.scale.rate_self.mul ((1-ρ)*log m)
  rw [mul_one] at b
  have ne := seq_nz.mp (show seq U (fun n => (m:ℚ)^N n - x n) ≠ 0 by
    rw [W.power_shift_val]; exact fun t => h (Subtype.ext t))
  have z := a.le b (by
    filter_upwards [near,ne] with n hn hn'
    have pm : 0 < (m:ℝ) := by exact_mod_cast zero_lt_one.trans hm
    have e := log_le_log (la_pos none hn')
      (show localAbs none ((m:ℚ)^N n - (x n:ℚ)) ≤ (m:ℝ)^((1-ρ)*(N n:ℝ)) by
        simpa [localAbs,abs_sub_comm] using hn)
    rw [Real.log_rpow pm] at e
    change _ ≤ _ * (N n:ℝ)
    rw [mul_right_comm (1-ρ)]
    exact e)
  linarith [mul_pos hr (log_pos (by exact_mod_cast hm : (1:ℝ) < m))]

theorem bounded_power (hm : 1 < m) {C : ℝ}
    (bound : ∀ᶠ n in (U : Filter ℕ), |(x n:ℝ) - (m:ℝ)^N n| ≤ C) :
    W.p 0 = log m ∧ W.Saving 0 (W.power m - W.N 0) ∧ W.power m - W.N 0 ∈ W.scale.K := by
  have h : W.power m - W.N 0 ∈ W.scale.K := by
    change (W.power m - W.N 0).val ∈ W.scale.small
    rw [← W.power_shift_val,W.scale.mem_small]
    apply (W.scale.rate_const 0).squeeze (W.scale.rate_const (log (max C 1)))
    filter_upwards [bound] with n hn
    refine ⟨Arithmetic.ht_nonneg _,?_⟩
    have e : (m:ℚ)^N n - (x n:ℚ) = (((m:ℤ)^N n - (x n:ℤ) : ℤ) : ℚ) := by simp
    rw [heightSeq,e,ht_int]
    simp only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,abs_sub_comm ((m:ℝ)^N n)]
    by_cases d : |(x n:ℝ) - (m:ℝ)^N n| = 0
    · rw [d,log_zero]
      exact log_nonneg (le_max_right _ _)
    exact log_le_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm d)) (hn.trans (le_max_left _ _))
  have g := W.power_shift_of_inf (zero_lt_one.trans hm) (by
    intros
    rw [W.scale.w_small none h]
    exact neg_neg_of_pos (log_pos (by exact_mod_cast hm)))
  exact ⟨g.1,g.2,h⟩

theorem power_min (hm : 1 < m) (odd : Odd m) (initial : W.p 0 = log m)
    (time : W.T ≤ 1) : 0 < W.h₀ := by
  have gt : 2 < m := by
    rcases odd with ⟨k,hk⟩
    omega
  have lt := log_lt_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast gt : (2:ℝ) < m)
  obtain ⟨r,hr,eq⟩ := low_mem W.p_cont W.T_nonneg
  rw [h₀,eq]
  linarith [(W.p_slope le_rfl hr.1 hr.2).1,
    mul_le_mul_of_nonneg_left (hr.2.trans time) log_two_pos.le]

theorem power_budget (exchange : W.Exchange) (hm : 1 < m) (odd : Odd m)
    (saving : W.Saving 0 (W.power m - W.N 0)) (base : W.power m - W.N 0 ∈ W.scale.B) :
    Budget W.p W.T W.BClass W.discounted := by
  apply W.budget_adjusted exchange base saving
  rw [add_sub_cancel,W.power_two odd,zero_add]
  obtain ⟨_,h⟩ := W.power_pure (zero_lt_one.trans hm)
  exact (W.scale.mem_O _).mp (W.scale.pure_su h).inv.mem


end Crossings.Geometry.Window
