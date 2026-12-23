module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset

noncomputable section

/-! A Cesàro to Abel lemma with indices starting at one. -/

variable {f : ℕ → ℂ} {c : ℂ} {r ε C : ℝ}

def residual (f : ℕ → ℂ) (c : ℂ) (n : ℕ) :=
  (∑ i ∈ range n, f (i+1)) - (n:ℂ) * c

lemma sublinear (hf : Tendsto (fun n : ℕ => (∑ i ∈ range n, f (i+1)) / (n:ℂ))
    atTop (𝓝 c)) (he : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, ‖residual f c n‖ ≤ C + ε * n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hf ε he)
  let B := ∑ k ∈ range (N+1), ‖residual f c k‖
  refine ⟨B,fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact le_add_of_le_of_nonneg
      (single_le_sum (f := fun k => ‖residual f c k‖) (fun k _ => norm_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hn))) (by positivity)
  have ht := hN n (by omega)
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hh : residual f c n = ((∑ i ∈ range n, f (i+1)) / (n:ℂ) - c) * n := by
    rw [residual,sub_mul,div_mul_cancel₀ _ hp,mul_comm c]
  rw [hh,norm_mul,Complex.norm_natCast,← dist_eq_norm]
  exact le_add_of_nonneg_of_le (by unfold B; exact sum_nonneg fun _ _ => norm_nonneg _)
    (mul_le_mul_of_nonneg_right ht.le (by positivity))

lemma radial_estimate (hr : 0 ≤ r) (hl : r < 1)
    (hf : Summable (fun n => f (n+1) * (r:ℂ)^(n+1)))
    (hC : ∀ n : ℕ, ‖residual f c n‖ ≤ C + ε * n) :
    ‖(1-(r:ℂ)) * (∑' n, f (n+1) * (r:ℂ)^(n+1)) - r * c‖ ≤
      C * (1-r) + ε * r := by
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  have hz : ‖(r:ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have hg := summable_geometric_of_lt_one hr hl
  have hu := (hasSum_coe_mul_geometric_of_norm_lt_one hr').summable
  have hm := (hg.mul_left C).add (hu.mul_left ε)
  let g (n : ℕ) := residual f c n * (r:ℂ)^n
  have hb (n : ℕ) : ‖g n‖ ≤ C*r^n + ε*(n*r^n) := by
    rw [show g n = _ from rfl,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,
      ← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg (g n)) hb hm
  have he : (∑' n, g n) =
      (∑' n, f (n+1) * (r:ℂ)^(n+1)) * (1-(r:ℂ))⁻¹ - (r:ℂ) / (1-r)^2 * c := by
    have ha := (summable_geometric_of_norm_lt_one hz).norm
    have hd := (hasSum_coe_mul_geometric_of_norm_lt_one hz).summable.mul_right c
    rw [← tsum_geometric_of_norm_lt_one hz,
      tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf.norm ha,
      ← tsum_coe_mul_geometric_of_norm_lt_one hz,← tsum_mul_right,
      eq_sub_iff_add_eq,← hs.of_norm.tsum_add hd,
      (hs.of_norm.add hd).tsum_eq_zero_add]
    simp only [g,residual,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_zero,add_zero,zero_add]
    apply tsum_congr
    intro n
    simp only [sub_mul,mul_right_comm (↑(n + 1) : ℂ) c,sub_add_cancel,sum_mul]
    apply sum_congr rfl
    intro k hk
    have h : k + 1 + (n-k) = n+1 := by have := mem_range.mp hk; omega
    rw [mul_assoc,← pow_add,h]
  have hk : ‖∑' n, g n‖ ≤ C*(1-r)⁻¹ + ε*(r/(1-r)^2) := by
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    rw [← tsum_geometric_of_lt_one hr hl,← tsum_coe_mul_geometric_of_norm_lt_one hr',
      ← tsum_mul_left,← tsum_mul_left,← (hg.mul_left C).tsum_add (hu.mul_left ε)]
    exact hs.tsum_le_tsum hb hm
  have hn : (1:ℂ) - r ≠ 0 := by exact_mod_cast (sub_pos.mpr hl).ne'
  have hi : (1-(r:ℂ)) * (∑' n, f (n+1) * (r:ℂ)^(n+1)) - r * c =
      (1-(r:ℂ))^2 * (∑' n, g n) := by
    rw [he]
    field_simp
  rw [hi,norm_mul,norm_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonneg (sub_pos.mpr hl).le]
  refine (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans_eq ?_
  have hh := (sub_pos.mpr hl).ne'
  field_simp

theorem cesaro_abel (hf : Tendsto (fun n : ℕ => (∑ i ∈ range n, f (i+1)) / (n:ℂ))
    atTop (𝓝 c)) (hs : ∀ r : ℝ, 0 < r → r < 1 →
      Summable (fun n => f (n+1) * (r:ℂ)^(n+1))) :
    Tendsto (fun r : ℝ => (1-(r:ℂ)) * ∑' n, f (n+1) * (r:ℂ)^(n+1))
      (𝓝[<] 1) (𝓝 c) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : Tendsto (fun r : ℝ => (1-(r:ℂ)) * (∑' n, f (n+1) * (r:ℂ)^(n+1)) - r*c)
      (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C,hC⟩ := sublinear hf (half_pos hε)
    have hl : Tendsto (fun r : ℝ => C * (1-r) + ε/2 * r) (𝓝[<] 1) (𝓝 (ε/2)) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ht |>.const_mul C).add (ht.const_mul (ε/2))
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num),
      hl.eventually (gt_mem_nhds (half_lt_self hε))] with r hr h
    rw [dist_zero_right]
    exact (radial_estimate hr.1.le hr.2 (hs r hr.1 hr.2) hC).trans_lt h
  simpa only [Function.comp_apply,sub_add_cancel,Complex.ofReal_one,one_mul,zero_add] using
    he.add (((Complex.continuous_ofReal.tendsto 1).comp ht).mul_const c)

end

end Collatz.Boundary
