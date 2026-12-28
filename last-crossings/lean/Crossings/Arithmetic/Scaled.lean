module
public import Crossings.Arithmetic.Local
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Scaled places and the escape term. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External

open scoped Topology
namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)


theorem Rate.unique {s : Scale U} {x : ℕ → ℝ} {a b : ℝ}
    (h : s.Rate x a) (g : s.Rate x b) : a = b :=
  h.eq.symm.trans g.eq

/-- The negative of the normalized logarithm of a local absolute value.
At zero this is defined to be zero. -/
def w (v : Place) (x : s.L) : ℝ :=
  -s.rate fun n => lv v (s.realiz x n)

theorem w_spec (v : Place) (x : s.L) :
    s.Rate (fun n => lv v (s.realiz x n)) (-s.w v x) := by
  rw [w,neg_neg]
  exact Bdd.rate_abs ((s.bdd x).mono (Eventually.of_forall fun _ => abs_lv_le _ _))

theorem w_spec' (v : Place) {x : s.L} {f : ℕ → ℚ} (e : seq U f = x.val) :
    s.Rate (fun n => lv v (f n)) (-s.w v x) :=
  (s.w_spec v x).congr ((s.realiz_eq e).symm.mono fun _ e => congrArg (lv v) e)

theorem abs_w_le (v : Place) (x : s.L) : |s.w v x| ≤ s.h x := by
  simpa only [abs_neg] using (s.w_spec v x).abs.le (s.h_spec x)
    (Eventually.of_forall fun _ => abs_lv_le _ _)

theorem w_small (v : Place) {x : s.L} (e : x ∈ s.K) : s.w v x = 0 :=
  abs_nonpos_iff.mp ((s.abs_w_le v x).trans_eq ((s.mem_K _).mp e))

@[simp] theorem w_zero (v : Place) : s.w v 0 = 0 := s.w_small v s.K.zero_mem
@[simp] theorem w_one (v : Place) : s.w v 1 = 0 := s.w_small v s.K.one_mem

theorem w_mul (v : Place) {x y : s.L} (hx : x ≠ 0) (hy : y ≠ 0) :
    s.w v (x*y) = s.w v x + s.w v y := by
  have e := s.w_spec' v (x := x*y) (f := fun n => s.realiz x n * s.realiz y n)
    (show seq U (s.realiz x) * seq U (s.realiz y) = _ by simp)
  have a := (s.w_spec v x).add (s.w_spec v y)
  rw [← neg_add] at a
  apply neg_injective
  refine (e.congr ?_).unique a
  filter_upwards [s.realiz_nz hx,s.realiz_nz hy] with n a b
  exact lv_mul v a b

@[simp] theorem w_inv (v : Place) (x : s.L) : s.w v x⁻¹ = -s.w v x := by
  have e := s.w_spec' v (x := x⁻¹) (f := fun n => (s.realiz x n)⁻¹)
    (show (seq U (s.realiz x))⁻¹ = _ by simp)
  simp only [lv_inv] at e
  exact neg_injective (e.unique (s.w_spec v x).neg)

@[simp] theorem w_neg (v : Place) (x : s.L) : s.w v (-x) = s.w v x := by
  have e := s.w_spec' v (x := -x) (f := fun n => -s.realiz x n)
    (show -(seq U (s.realiz x)) = _ by simp)
  simp only [lv_neg] at e
  exact neg_injective (e.unique (s.w_spec v x))

theorem w_div (v : Place) {x y : s.L} (hx : x ≠ 0) (hy : y ≠ 0) :
    s.w v (x/y) = s.w v x - s.w v y := by
  rw [div_eq_mul_inv,s.w_mul v hx (inv_ne_zero hy),s.w_inv,sub_eq_add_neg]

theorem w_add (v : Place) {x y : s.L} (hx : x ≠ 0) (hy : y ≠ 0) (h : x+y ≠ 0) :
    min (s.w v x) (s.w v y) ≤ s.w v (x+y) := by
  have a : seq U (fun n => s.realiz x n + s.realiz y n) = (x+y).val := by
    change seq U (s.realiz x) + seq U (s.realiz y) = _
    simp
  have e := s.w_spec' v (x := x+y) a
  have g := (s.rate_const (log 2)).add ((s.w_spec v x).max (s.w_spec v y))
  have m : max (-s.w v x) (-s.w v y) = -min (s.w v x) (s.w v y) := by
    rcases le_total (s.w v x) (s.w v y) with l|l
    · rw [max_eq_left (neg_le_neg l),min_eq_left l]
    · rw [max_eq_right (neg_le_neg l),min_eq_right l]
  rw [zero_add,m] at g
  apply neg_le_neg_iff.mp
  apply e.le g
  filter_upwards [s.realiz_nz hx,s.realiz_nz hy,s.realiz_nz h,s.realiz_eq a] with n hn gn ln an
  exact lv_add v hn gn (an.trans_ne ln)

theorem lp_spec (v : Place) (x : s.L) :
    s.Rate (fun n => lp v (s.realiz x n)) (max (-s.w v x) 0) :=
  (s.w_spec v x).max (s.rate_const 0)

theorem w_bound (x : s.L) (S : Finset Place) :
    ∑ v ∈ S, max (-s.w v x) 0 ≤ s.h x :=
  (rate_sum S (fun v _ => s.lp_spec v x)).le (s.h_spec x)
    (Eventually.of_forall fun _ => part_height_le _ _)

theorem summable_neg (x : s.L) : Summable fun v => max (-s.w v x) 0 :=
  summable_of_sum_le (fun _ => le_max_right _ _) (s.w_bound x)

theorem summable_pos (x : s.L) : Summable fun v => max (s.w v x) 0 := by
  simpa only [s.w_inv,neg_neg] using s.summable_neg x⁻¹

theorem decomp (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total r 0 with e|e
  · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e),zero_sub,neg_neg]
  · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e),sub_zero]

theorem summable (x : s.L) : Summable fun v => s.w v x :=
  ((s.summable_pos x).sub (s.summable_neg x)).congr fun _ => decomp _

def E (S : Finset Place) (x : s.L) := s.h x - ∑ v ∈ S, max (-s.w v x) 0

theorem E_spec (S : Finset Place) (x : s.L) :
    s.Rate (fun n => tail S (s.realiz x n)) (s.E S x) :=
  (s.h_spec x).sub (rate_sum S fun v _ => s.lp_spec v x)

theorem E_spec' (S : Finset Place) {x : s.L} {f : ℕ → ℚ} (e : seq U f = x.val) :
    s.Rate (fun n => tail S (f n)) (s.E S x) :=
  (s.E_spec S x).congr ((s.realiz_eq e).symm.mono fun _ e => congrArg (tail S) e)

def e (x : s.L) := s.h x - ∑' v, max (-s.w v x) 0

theorem E_limit (x : s.L) : Tendsto (fun S => s.E S x) atTop (𝓝 (s.e x)) :=
  tendsto_const_nhds.sub (s.summable_neg x).hasSum

theorem E_nonneg (S : Finset Place) (x : s.L) : 0 ≤ s.E S x :=
  sub_nonneg.mpr (s.w_bound x S)

theorem e_nonneg (x : s.L) : 0 ≤ s.e x :=
  ge_of_tendsto (s.E_limit x) (Eventually.of_forall fun _ => s.E_nonneg _ x)

theorem e_le (x : s.L) : s.e x ≤ s.h x :=
  sub_le_self _ (tsum_nonneg fun _ => le_max_right _ _)

theorem E_mul (S : Finset Place) (x y : s.L) :
    s.E S (x*y) ≤ s.E S x + s.E S y := by
  have a := s.E_spec' S (x := x*y) (f := fun n => s.realiz x n * s.realiz y n)
    (show seq U (s.realiz x) * seq U (s.realiz y) = _ by simp)
  exact a.le ((s.E_spec S x).add (s.E_spec S y))
    (Eventually.of_forall fun _ => tail_mul _ _ _)

theorem E_add (S : Finset Place) (hi : none ∈ S) (x y : s.L) :
    s.E S (x+y) ≤ s.E S x + s.E S y := by
  have a := s.E_spec' S (x := x+y) (f := fun n => s.realiz x n + s.realiz y n)
    (show seq U (s.realiz x) + seq U (s.realiz y) = _ by simp)
  exact a.le ((s.E_spec S x).add (s.E_spec S y))
    (Eventually.of_forall fun _ => tail_add S hi _ _)

theorem e_mul (x y : s.L) : s.e (x*y) ≤ s.e x + s.e y :=
  le_of_tendsto_of_tendsto (s.E_limit _) ((s.E_limit _).add (s.E_limit _))
    (Eventually.of_forall fun _ => s.E_mul _ x y)

theorem e_add (x y : s.L) : s.e (x+y) ≤ s.e x + s.e y :=
  le_of_tendsto_of_tendsto (s.E_limit _) ((s.E_limit _).add (s.E_limit _))
    ((ev_mem none).mono fun _ h => s.E_add _ h x y)

theorem e_small {x : s.L} (h : x ∈ s.K) : s.e x = 0 :=
  le_antisymm ((s.e_le x).trans_eq ((s.mem_K _).mp h)) (s.e_nonneg x)

def O : Subalgebra s.K s.L where
  carrier := {x | s.e x = 0}
  one_mem' := s.e_small s.K.one_mem
  zero_mem' := s.e_small s.K.zero_mem
  mul_mem' := by
    intro x y (hx : s.e x = 0) (hy : s.e y = 0)
    exact le_antisymm ((s.e_mul _ _).trans_eq (by rw [hx,hy,add_zero])) (s.e_nonneg _)
  add_mem' := by
    intro x y (hx : s.e x = 0) (hy : s.e y = 0)
    exact le_antisymm ((s.e_add _ _).trans_eq (by rw [hx,hy,add_zero])) (s.e_nonneg _)
  algebraMap_mem' a := s.e_small a.property

theorem mem_O (x : s.L) : x ∈ s.O ↔ s.e x = 0 := Iff.rfl

theorem e_inverse (x : s.L) :
    s.e x⁻¹ = s.e x - (∑' v, s.w v x) := by
  have a : (∑' v, s.w v x) = (∑' v, max (s.w v x) 0) - ∑' v, max (-s.w v x) 0 := by
    rw [← (s.summable_pos x).tsum_sub (s.summable_neg x)]
    exact tsum_congr fun _ => (decomp _).symm
  simp only [e,h_inv,w_inv,neg_neg,a]
  ring

theorem e_inv {x : s.L} (h : x ∈ s.O) :
    s.e x⁻¹ = -(∑' v, s.w v x) := by
  rw [s.e_inverse,(s.mem_O _).mp h,zero_sub]

theorem zero_rates {x : s.L} (hx : x ∈ s.O) (hw : ∀ v, 0 ≤ s.w v x) : x ∈ s.K := by
  have e : s.e x = 0 := hx
  rw [Scale.e] at e
  have h : ∀ v, max (-s.w v x) 0 = 0 := fun v => max_eq_right (neg_nonpos.mpr (hw v))
  simp only [h,tsum_zero,sub_zero] at e
  exact (s.mem_K _).mpr e

end Scale
end Crossings.Arithmetic
