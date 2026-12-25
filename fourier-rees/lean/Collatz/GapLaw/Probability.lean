module

public import Collatz.GapLaw.Labels

/-!
# Fixed and geometric gap laws as mixtures over the excess
-/

@[expose] public section

namespace Collatz.GapLaw

open Filter Topology Function Finset Fourier Rees Matching Real
open Classical

noncomputable section

/-- The index n of a fixed law is S−s. -/
inductive Law
  | fixed (n : ℕ)
  | geometric (μ : ℝ)

def Law.Valid (ε : ℝ) (s : ℕ) : Law → Prop
  | .fixed n => ε*s ≤ n
  | .geometric μ => 1+ε ≤ μ

def Law.weight (s : ℕ) : Law → ℕ → ℝ
  | .fixed n => fun j => if j = n then 1 else 0
  | .geometric μ => mass μ s

def uniform (s : ℕ) (hs : 0 < s) (n : ℕ) := sample hs (Nat.le_add_right s n)

def value {s : ℕ} (hs : 0 < s) (n : ℕ) (P : Schedule → Prop) :=
  (uniform s hs n).prob fun W => P (schedule (s+n) W)

def prob {s : ℕ} (hs : 0 < s) (d : Law) (P : Schedule → Prop) :=
  ∑' n, d.weight s n * value hs n P

variable {ε μ : ℝ} {s : ℕ} {d : Law}

theorem product (hs : 0 < s) (μ : ℝ) (p : Outcome s) :
    mass μ s p.val.1 * (uniform s hs p.val.1).w p.val.2 =
      ∏ i : Fin s, μ⁻¹ * (1-μ⁻¹)^failures p i := by
  have hc := card_pos.mpr (inhabited hs (Nat.le_add_right s p.val.1))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,
    sum_failures,mass]
  change _ * (((words s (s+p.val.1)).card:ℝ)⁻¹) = _
  field_simp

theorem weight_sum (he : 0 < ε) (hs : 0 < s) (h : d.Valid ε s) :
    HasSum (d.weight s) 1 := by
  cases d with
  | fixed n => exact hasSum_ite_eq n 1
  | geometric μ =>
    change 1+ε ≤ μ at h
    exact normalized (by linarith) hs

theorem weight_nn (he : 0 < ε) (h : d.Valid ε s) (n : ℕ) : 0 ≤ d.weight s n := by
  cases d with
  | fixed j => simp only [Law.weight]; split <;> norm_num
  | geometric μ =>
    change 1+ε ≤ μ at h
    exact nonneg (by linarith) s n

theorem value_bounds (hs : 0 < s) (n : ℕ) (P : Schedule → Prop) :
    0 ≤ value hs n P ∧ value hs n P ≤ 1 := by
  let p := uniform s hs n
  constructor
  · refine (p.mean_const 0).symm.le.trans (p.mean_mono fun i _ => ?_)
    split <;> norm_num
  refine le_trans (p.mean_mono fun i _ => ?_) (p.mean_const 1).le
  split <;> norm_num

theorem fixed_prob (hs : 0 < s) (n : ℕ) (P : Schedule → Prop) :
    prob hs (.fixed n) P = value hs n P := by
  simp [prob,Law.weight]

end

end Collatz.GapLaw
