module
public import Crossings.Orbit.States

/-! Relative affine coordinates, their size, and invariance under a change of dates. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

def R (i j : ℕ → ℕ) : W.scale.L := W.X j / W.X i

def D (i j : ℕ → ℕ) : W.scale.L := (W.S j - W.S i) / W.X i

def BClass (t u : ℝ) : Prop :=
  W.S (W.date u) - W.S (W.date t) ∈ W.scale.B

def Shadow (c d : ℝ) : Prop := ∃ C : W.scale.L, ∃ a b : W.scale.K,
  W.S (W.I c) = C + W.X (W.I c) * a.val ∧
  W.S (W.I d) = C + W.X (W.I d) * b.val

theorem R_ne (i j : ℕ → ℕ) : W.R i j ≠ 0 :=
  div_ne_zero (W.X_ne j) (W.X_ne i)

theorem R_unit (i j : ℕ → ℕ) : W.scale.SU (places corePrimes) (W.R i j) :=
  (W.X_unit j).div (W.X_unit i)

theorem R_B (i j : ℕ → ℕ) : W.R i j ∈ W.scale.B :=
  W.scale.B.div_mem (W.X_B j) (W.X_B i)

theorem D_int (i j : ℕ → ℕ) : W.D i j ∈ W.scale.O := by
  rw [D,div_eq_mul_inv]
  exact W.scale.O.mul_mem (W.scale.O.sub_mem (W.S_int j) (W.S_int i)) (W.X_unit i).inv.mem

theorem R_mul (i j : ℕ → ℕ) : W.X i * W.R i j = W.X j :=
  mul_div_cancel₀ _ (W.X_ne i)

theorem D_mul (i j : ℕ → ℕ) : W.X i * W.D i j = W.S j - W.S i :=
  mul_div_cancel₀ _ (W.X_ne i)

theorem D_eq (i j : ℕ → ℕ) : W.D i j = W.R i j * W.N j - W.N i := by
  apply mul_left_cancel₀ (W.X_ne i)
  rw [W.D_mul,mul_sub,← mul_assoc,W.R_mul,S,S]
  ring

theorem R_val (hi : Within U J i) (hj : Within U J j) :
    seq U (fun n => Finite.px (x n) (j n) / Finite.px (x n) (i n)) = (W.R i j).val := by
  change seq U (fun n => Finite.px (x n) (j n)) / seq U (fun n => Finite.px (x n) (i n)) = _
  rw [W.X_val hj,W.X_val hi]
  rfl

theorem D_val (hi : Within U J i) (hj : Within U J j) :
    seq U (fun n => Finite.px (x n) (j n) / Finite.px (x n) (i n) *
      step^[j n] (x n) - step^[i n] (x n)) = (W.D i j).val := by
  change seq U (fun n => Finite.px (x n) (j n) / Finite.px (x n) (i n)) *
    seq U (fun n => (step^[j n] (x n):ℚ)) - seq U (fun n => (step^[i n] (x n):ℚ)) = _
  rw [W.R_val hi hj,W.N_val hj,W.N_val hi,W.D_eq]
  rfl

theorem R_height (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) :
    W.scale.h (W.R i j) ≤ (log 2 + log 3) * |u-t| := by
  have a : W.scale.Rate (fun n => (i n:ℝ)) t := li
  have b : W.scale.Rate (fun n => (j n:ℝ)) u := lj
  apply (W.scale.h_spec' (x := W.R i j) (W.R_val hi hj)).le
    ((b.sub a).abs.mul (log 2 + log 3))
  filter_upwards with n
  rw [mul_comm]
  exact Finite.ratio_height _ _ _

theorem D_height (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) :
    W.scale.h (W.D i j) ≤ log 4 * |u-t| := by
  have a : W.scale.Rate (fun n => (i n:ℝ)) t := li
  have b : W.scale.Rate (fun n => (j n:ℝ)) u := lj
  apply (W.scale.h_spec' (x := W.D i j) (W.D_val hi hj)).le
    ((b.sub a).abs.mul (log 4))
  filter_upwards with n
  rw [mul_comm]
  exact Finite.shift_height _ _ _

theorem same_time (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j t) :
    W.R i j ∈ W.scale.K ∧ W.D i j ∈ W.scale.K := by
  constructor
  · apply (W.scale.mem_K _).mpr
    exact le_antisymm (by simpa using W.R_height hi hj li lj) (W.scale.h_nonneg _)
  · apply (W.scale.mem_K _).mpr
    exact le_antisymm (by simpa using W.D_height hi hj li lj) (W.scale.h_nonneg _)

theorem small_B {a : W.scale.L} (h : a ∈ W.scale.K) : a ∈ W.scale.B :=
  W.scale.B.algebraMap_mem ⟨a,h⟩

theorem same_B (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j t) :
    W.S j - W.S i ∈ W.scale.B := by
  rw [← W.D_mul]
  exact W.scale.B.mul_mem (W.X_B i) (W.small_B (W.same_time hi hj li lj).2)

theorem X_two (hi : Within U J i) (li : Lim U H i t) :
    W.scale.w Arithmetic.v2 (W.X i) = t * log 2 := by
  have self : lv v2 2 = -log 2 := by simpa [v2,two] using lv_p_self two
  have other : lv v2 3 = 0 := by simpa [v2,two,three] using lv_p_other two three primes_ne
  have a : W.scale.Rate (fun n => (i n:ℝ)) t := li
  rw [mul_comm]
  apply neg_injective
  rw [← neg_mul]
  apply (W.scale.w_spec' v2 (x := W.X i) (W.X_val hi)).unique
  apply (a.mul (-log 2)).congr
  filter_upwards with n
  rw [Finite.px,lv_div _ (by positivity) (by positivity),lv_pow,lv_pow,self,other,mul_zero,sub_zero,
    mul_comm]

theorem BClass_iff (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) :
    W.BClass t u ↔ W.S j - W.S i ∈ W.scale.B := by
  have m := W.same_B hi (W.at_date t) li (W.date_lim (W.lim_mem hi li))
  have n := W.same_B hj (W.at_date u) lj (W.date_lim (W.lim_mem hj lj))
  unfold BClass
  constructor
  · intro h
    convert W.scale.B.sub_mem (W.scale.B.add_mem h m) n using 1
    ring
  · intro h
    convert W.scale.B.sub_mem (W.scale.B.add_mem h n) m using 1
    ring

theorem shadow_iff {c d : ℝ} :
    W.Shadow c d ↔ ∃ a b : W.scale.K,
      W.D (W.I c) (W.I d) = a.val + W.R (W.I c) (W.I d)*b.val := by
  constructor
  · rintro ⟨z,a,b,ha,hb⟩
    refine ⟨-a,b,?_⟩
    apply mul_left_cancel₀ (W.X_ne (W.I c))
    rw [W.D_mul,mul_add,← mul_assoc,W.R_mul,ha,hb]
    change _ = W.X (W.I c) * (-a.val) + _
    ring
  · rintro ⟨a,b,h⟩
    refine ⟨W.S (W.I c) + W.X (W.I c) * a.val,-a,b,?_,?_⟩
    · change _ = _ + W.X (W.I c) * (-a.val)
      ring
    · have e := W.D_mul (W.I c) (W.I d)
      rw [h,mul_add,← mul_assoc,W.R_mul] at e
      rw [add_assoc,e]
      ring

end Crossings.Geometry.Window
