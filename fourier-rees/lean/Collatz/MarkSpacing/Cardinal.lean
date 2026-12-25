module

public import Collatz.MarkSpacing.Diameter

/-!
# Mass of the candidates with few whites
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

variable {C p z : ℝ} {n : ℕ}

theorem inexpensive (hp : Bias p) (hC : 0 < C) (hb : Bound C) (hn : Large C n)
    {a : ℕ → ℝ} (ha : Schedule a (12*n))
    (S : Finset Point) (h : ∀ P ∈ S, Good p z n P)
    (hw : ∀ P ∈ S, 20*whites a (12*n) (amp z P) ≤ n) :
    (S.card:ℝ) * U p n ≤ ((cap:ℝ)+10) / v n := by
  have hv : (0:ℝ) < v n := by exact_mod_cast v_pos n
  have h1 := ha.cover (amp z) S (fun _ => U p n)
    (fun i hi => (h i hi).amplitude.2) hw
    (by positivity : 0 ≤ ((cap:ℝ)+10) / (v n:ℝ)^3)
    (fun T ht he => by
      rw [sum_const,nsmul_eq_mul]
      exact interval_mass hp hC hb hn T (fun i hi => h i (ht hi)) he)
  rw [sum_const,nsmul_eq_mul] at h1
  refine h1.trans_eq ?_
  rw [show (2:ℝ)^n = v n by simp [v]]
  field_simp

end

end Collatz.MarkSpacing
