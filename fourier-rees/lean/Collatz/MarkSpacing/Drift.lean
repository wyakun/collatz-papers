module

public import Collatz.MarkSpacing.Bands

/-!
# Uniform time span after multiplication by the atom scale
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

def U (p : ℝ) (n : ℕ) := Barrier.scale (base n) (Barrier.drift A B p)

lemma U_nn (p : ℝ) (n : ℕ) : 0 ≤ U p n := by
  rw [U,Barrier.scale]
  positivity

variable {n : ℕ} {p z : ℝ} {P R : Point}

lemma U_mul (p : ℝ) (n : ℕ) :
    U p n * depth n = 1/(depth n:ℝ) + |Barrier.drift A B p| := by
  have hd := depth_pos n
  rw [U,Barrier.scale,root_base,base,Nat.cast_pow]
  field_simp

lemma U_small (hp : Bias p) (n : ℕ) :
    U p n * (v n:ℝ)^4 ≤ 4 := by
  have hd : (1:ℝ) ≤ depth n := by exact_mod_cast (depth_pos n : 1 ≤ depth n)
  have hs : |Barrier.drift A B p| ≤ 3 := by
    rw [Barrier.drift,A,abs_le]
    have h := A_upper
    rw [A,abs_le] at h
    constructor <;> nlinarith [hp.1,hp.2,B_pos,log4_upper]
  refine (mul_le_mul_of_nonneg_left (depth_large n) (U_nn p n)).trans ?_
  rw [U_mul]
  have hx : 1/(depth n:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

theorem Good.span (h : Good p z n P) (h' : Good p z n R) :
    U p n * |(P.1:ℝ)-R.1| ≤ ((cap:ℝ)+6)*v n := by
  have hm := base_pos n
  have hd := depth_pos n
  have h1 : (1:ℝ)/base n * |(P.1:ℝ)-R.1| ≤ cap := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    exact h.time_diff h'
  have h2 : |Barrier.drift A B p| / (depth n:ℝ) * |(P.1:ℝ)-R.1| ≤ 6*v n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hu : (1:ℝ) ≤ width n := by
      rw [width]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (hd : 1 ≤ depth n)) (v_real _)
    apply le_trans (h.drift_diff h')
    unfold width at hu ⊢
    nlinarith only [hu,B_upper,mul_le_mul_of_nonneg_right B_upper (by linarith :
      0 ≤ (depth n:ℝ)*v n)]
  rw [U,Barrier.scale,root_base,add_mul]
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_left (v_real n) (Nat.cast_nonneg (α:=ℝ) cap)]

end

end Collatz.MarkSpacing
