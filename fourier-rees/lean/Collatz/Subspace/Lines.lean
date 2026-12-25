module

public import Collatz.Subspace.External
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two obstructions on a fixed rational line

The Fourier argument uses the distance from the diagonal. The
cycle argument uses divisibility of a coordinate after fixing a
line. We keep the two estimates together to make their common
external input visible.
-/

@[expose] public section

namespace Collatz.Subspace

open Finset

variable {X Y a b A B : ℤ}

lemma diagonal (hd : X ≠ Y) (hb : b ≠ 0) (h : a*X = b*Y) :
    |X| ≤ |b| * |X-Y| := by
  have hab : b-a ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at h
    exact hd (mul_left_cancel₀ hb h)
  have hp : 1 ≤ |b-a| := by rw [abs_eq_max_neg]; omega
  calc
    _ ≤ |b-a| * |X| := le_mul_of_one_le_left (abs_nonneg _) hp
    _ = _ := by
      rw [← abs_mul,← abs_mul,sub_mul,h,mul_sub]

lemma line_product (hc : Opposite A B) (hx : X ≠ 0) (ha : a ≠ 0)
    (hX : A ∣ X) (hY : B ∣ Y) (h : a*X = b*Y) :
    A*B ≤ |a| * |X| := by
  obtain ⟨u,rfl⟩ := hX
  have hd : B ∣ A*(a*u) := by
    rw [mul_left_comm,h]
    exact dvd_mul_of_dvd_right hY _
  have ht := Int.dvd_of_dvd_mul_right_of_gcd_one hd hc.symm.coprime
  have hh : A*B ∣ a*(A*u) := by
    rw [mul_left_comm]
    exact mul_dvd_mul_left _ ht
  rw [← abs_mul]
  exact Int.le_of_dvd (abs_pos.mpr (mul_ne_zero ha hx)) (by rwa [dvd_abs])

lemma line_bounds (lines : Finset (ℤ × ℤ)) :
    ∃ T : ℤ, 0 < T ∧ ∀ w ∈ lines, |w.1| ≤ T ∧ |w.2| ≤ T := by
  classical
  refine ⟨1 + ∑ w ∈ lines, (|w.1| + |w.2|),?_,?_⟩
  · have hn : 0 ≤ ∑ w ∈ lines, (|w.1| + |w.2|) :=
      sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    omega
  intro w hw
  have ht := single_le_sum (s := lines) (f := fun z => |z.1| + |z.2|)
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hw
  have := abs_nonneg w.1
  have := abs_nonneg w.2
  omega

/-- A uniform obstruction for each fixed exponent. -/
def Uniform (r : ℕ) (T : ℤ) : Prop :=
  ∀ A B X Y : ℤ, Opposite A B → A ∣ X → B ∣ Y →
    X ≠ 0 → Y ≠ 0 → X ≠ Y →
    (|X| * |X-Y|)^r * height X Y ≤ (A*B)^r →
    |X| ≤ T * |X-Y| ∧ A*B ≤ T * |X|

/-- Conditional on the printed external statement. All line and
divisibility arguments are proved here with integer arithmetic. -/
theorem uniform (ext : External.Schlickewei23) {r : ℕ} (hr : 0 < r) :
    ∃ T : ℤ, 0 < T ∧ Uniform r T := by
  obtain ⟨lines,hl⟩ := ext r hr
  obtain ⟨T,hT,ht⟩ := line_bounds lines
  refine ⟨T,hT,?_⟩
  intro A B X Y hc hX hY hx hy hd h
  have hp : ∃ w ∈ lines, w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1*X = w.2*Y := by
    obtain ⟨m,n,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hc
    · apply hl X Y hx hy hd m 0 0 n hX (by simp) (by simp) hY
      simpa only [pow_zero,mul_one] using h
    apply hl X Y hx hy hd 0 m n 0 (by simp) hX hY (by simp)
    simpa only [pow_zero,one_mul,mul_one] using h
  obtain ⟨w,hw,ha,hb,he⟩ := hp
  exact ⟨(diagonal hd hb he).trans
      (mul_le_mul_of_nonneg_right (ht w hw).2 (abs_nonneg _)),
    (line_product hc hx ha hX hY he).trans
      (mul_le_mul_of_nonneg_right (ht w hw).1 (abs_nonneg _))⟩

end Collatz.Subspace
