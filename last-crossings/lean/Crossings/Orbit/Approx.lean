module
public import Crossings.Orbit.Power

/-! State approximation up to any prescribed date before loss of the initial height. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {N J x : ℕ → ℕ} {m : ℕ} {ρ : ℝ}
variable (W : Window U (Finite.size N) J x)

variable {i : ℕ → ℕ} {t : ℝ}

theorem early_positive (hi : Within U J i) (li : Lim U (Finite.size N) i t)
    (ht : t * log 2 < W.p 0) : 0 < low W.p 0 t := by
  have mem := W.lim_mem hi li
  obtain ⟨r,hr,e⟩ := low_mem W.p_cont mem.1
  rw [e]
  linarith [(W.p_slope le_rfl hr.1 (hr.2.trans mem.2)).1,
    mul_le_mul_of_nonneg_right hr.2 log_two_pos.le]

/-- The state at i is approximated by the odd power divided by its slope.
Even if the difference is zero the strict final inequality still holds,
since our convention gives w(0) = 0 and the limiting height is positive. -/
theorem power_comparison (hm : 1 < m) (odd : Odd m)
    (hi : Within U J i) (li : Lim U (Finite.size N) i t) (init : W.p 0 = log m)
    (save : W.Saving 0 (W.power m - W.N 0)) (ht : t * log 2 < log m) :
    let u := W.power m / W.X i
    0 < W.p t ∧ (∃ P, Pure P u.val) ∧ W.scale.w v2 u = -t * log 2 ∧
      W.scale.w none u = -W.p t ∧ -W.p t < W.scale.w none (W.N i - u) := by
  have mem := W.lim_mem hi li
  have mpos := W.early_positive hi li (ht.trans_eq init.symm)
  have pt := mpos.trans_le (low_le W.p_cont (u := t) ⟨mem.1,le_rfl⟩)
  have q := W.ordered_piece (i := 0) (Eventually.of_forall fun _ => Nat.zero_le _) hi
    (W.lim_const 0) li mem.1 mpos
  have slope := q.1
  rw [R,W.X0,div_one] at slope
  have hn := W.power_ne (zero_lt_one.trans hm)
  have xn := W.X_ne i
  refine ⟨pt,?_,?_,?_,?_⟩
  · obtain ⟨P,hP⟩ := W.power_pure (zero_lt_one.trans hm)
    exact ⟨P ∪ corePrimes,(hP.mono Finset.subset_union_left).div
      ((W.X_pure _).mono Finset.subset_union_right)⟩
  · rw [W.scale.w_div _ hn xn,W.power_two odd,W.X_two hi li,zero_sub,neg_mul]
  · rw [W.scale.w_div _ hn xn,slope,W.power_inf,init]
    ring
  · have term : W.Saving 0 (W.D 0 i) := ⟨W.D_int _ _,fun _ => by linarith [q.2.1]⟩
    have err := term.add save.neg
    have e : W.N i - W.power m / W.X i =
        (W.D 0 i + -(W.power m - W.N 0)) / W.X i := by
      rw [W.D_eq,R,W.X0,div_one]
      field_simp
      ring
    rw [e]
    by_cases z : W.D 0 i + -(W.power m - W.N 0) = 0
    · rw [z,zero_div,W.scale.w_zero]
      exact neg_neg_of_pos pt
    rw [W.scale.w_div _ z xn,slope]
    linarith [err.2 z]

end Crossings.Geometry.Window
