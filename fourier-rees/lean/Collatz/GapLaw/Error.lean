module

public import Collatz.GapLaw.Mixture

/-!
# Transport of relative probability errors, including one-sided tests
-/

@[expose] public section

namespace Collatz.GapLaw

open Filter Topology Function Finset Fourier Rees Matching Real
open Classical

noncomputable section

variable {s : ℕ} {ε u B c : ℝ} {d : Law} {P : Schedule → Prop}

theorem value_sum (he : 0 < ε) (hs : 0 < s) (h : d.Valid ε s) (P : Schedule → Prop) :
    HasSum (fun n => d.weight s n * value hs n P) (prob hs d P) :=
  (weighted_sum he hs h (fun n => (value_bounds hs n P).1)
    (fun n => (value_bounds hs n P).2)).hasSum

theorem error_sum (he : 0 < ε) (hs : 0 < s) (h : d.Valid ε s)
    (B : ℝ) (P : Schedule → Prop) :
    HasSum (fun n => d.weight s n * (B * value hs n P - 1)) (B * prob hs d P - 1) := by
  refine (((value_sum he hs h P).mul_left B).sub (weight_sum he hs h)).congr_fun ?_
  intro n
  ring

theorem relative (he : 0 < ε) (hs : 0 < s) (h : d.Valid ε s) (hu : Margin ε u)
    (hB : 1 ≤ B) (hc : 0 ≤ c)
    (hg : ∀ n : ℕ, u*s ≤ n → |B * value hs n P - 1| ≤ c) :
    |B * prob hs d P - 1| ≤ c + B * cutBase ε u ^ s := by
  have ht := error_sum he hs h B P
  rw [← ht.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using ht.summable.abs)).trans ?_
  simp_rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nn he h _)]
  refine mixture he hs h hu (by linarith) hc (fun _ => abs_nonneg _) ?_ hg
  intro n
  obtain ⟨hl,hr⟩ := value_bounds hs n P
  rw [abs_le]
  have h₀ : 0 ≤ B := by linarith
  constructor <;> nlinarith

theorem upper (he : 0 < ε) (hs : 0 < s) (h : d.Valid ε s) (hu : Margin ε u)
    (hB : 1 ≤ B) (hc : 0 ≤ c)
    (hg : ∀ n : ℕ, u*s ≤ n → B * value hs n P ≤ 1 + c) :
    B * prob hs d P ≤ 1 + (c + B * cutBase ε u ^ s) := by
  have h₀ : 0 ≤ B := by linarith
  have ha := (value_sum he hs h P).mul_left B
  have ht : (∑' n, d.weight s n * (B * value hs n P)) = B * prob hs d P :=
    (ha.congr_fun (fun n => (mul_left_comm B (d.weight s n) (value hs n P)).symm)).tsum_eq
  rw [← ht,← add_assoc]
  exact mixture he hs h hu h₀ (by linarith)
    (fun n => mul_nonneg h₀ (value_bounds hs n P).1)
    (fun n => mul_le_of_le_one_right h₀ (value_bounds hs n P).2) hg

end

end Collatz.GapLaw
