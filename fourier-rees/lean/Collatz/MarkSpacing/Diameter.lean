module

public import Collatz.MarkSpacing.Span

/-!
# One final interval on the scale of a crossing atom
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

variable {C p z : ℝ} {n : ℕ}

theorem interval_mass (hp : Bias p) (hC : 0 < C) (hb : Bound C) (hn : Large C n)
    (S : Finset Point) (h : ∀ P ∈ S, Good p z n P)
    (he : ∀ P ∈ S, ∀ R ∈ S, (4:ℝ)^(12*n) * |amp z P-amp z R| ≤ 1) :
    (S.card:ℝ) * U p n ≤ ((cap:ℝ)+10) / (v n:ℝ)^3 := by
  let f (P : Point) := U p n * P.1
  have hf (P R : Point) : |f P-f R| = U p n * |(P.1:ℝ)-R.1| := by
    rw [show f P-f R = U p n * ((P.1:ℝ)-R.1) by unfold f; ring,
      abs_mul,abs_of_nonneg (U_nn p n)]
  have h1 (P : Point) (hP : P ∈ S) (R : Point) (hR : R ∈ S) :
      |f P-f R| ≤ ((cap:ℝ)+6)*v n := by
    rw [hf]
    exact (h P hP).span (h R hR)
  have h2 (P : Point) (hP : P ∈ S) (R : Point) (hR : R ∈ S) (hx : P ≠ R) :
      U p n * (v n:ℝ)^4 ≤ |f P-f R| := by
    rw [hf]
    exact mul_le_mul_of_nonneg_left
      ((h P hP).separation (h R hR) hC hb hn (he P hP R hR) hx) (U_nn p n)
  have h3 := span_count f S (mul_nonneg (U_nn p n) (by positivity))
    (by positivity : (0:ℝ) ≤ (cap+6:ℝ)*v n) h1 h2
  have hv : (0:ℝ) < v n := by exact_mod_cast v_pos n
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hv
  nlinarith only [h3,U_small hp n,v_real n]

end

end Collatz.MarkSpacing
