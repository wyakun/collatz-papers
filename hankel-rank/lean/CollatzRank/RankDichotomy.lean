module

public import CollatzRank.QuadraticRank
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The rank dichotomy with the extended nonnegative liminf. In particular a sequence of
ranks growing faster than sqrt N cannot produce a spurious real liminf of zero. -/

@[expose] public section
namespace CollatzRank
open Filter Topology Real
noncomputable section

def normRank (x : ℤ) (N : ℕ) := ENNReal.ofReal ((bestRank x N:ℝ) / √(N:ℝ))

theorem strict_rank {x : ℤ} (hx : 0 < x) (hn : ¬OrbitPeriodic x) :
    ∀ᶠ N : ℕ in atTop, (√(8*(N:ℝ)+9)-3)/2 < bestRank x N := by
  let m := (x+1).natAbs
  have hm : x+1 < 2^m := by
    have h₁ : (m:ℤ) < 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
    have h₂ : (m:ℤ) = x+1 := by
      rw [show m = (x+1).natAbs from rfl, Int.natCast_natAbs, abs_of_pos (by omega)]
    exact (le_of_eq h₂.symm).trans_lt h₁
  filter_upwards [eventually_ge_atTop (2*m),eventually_ge_atTop 128] with N hmN hN
  let d := bestRank x N
  have h : N < d*(d+3)/2 := rank_threshold hx hm hmN hN hn
  have h₀ : (2:ℝ)*N < (d:ℝ)*(d+3) := by exact_mod_cast (show 2*N < d*(d+3) by omega)
  have h₂ : √(8*(N:ℝ)+9) < 2*(d:ℝ)+3 := by
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    nlinarith
  show (√(8*(N:ℝ)+9)-3)/2 < (d:ℝ)
  linarith

theorem periodic_normRank {x : ℤ} (h : OrbitPeriodic x) :
    Tendsto (normRank x) atTop (𝓝 0) := by
  obtain ⟨s,p,hp,hper⟩ := h
  have ht : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hf := ENNReal.tendsto_ofReal (ht.const_div_atTop ((s+p:ℕ):ℝ))
  rw [ENNReal.ofReal_zero] at hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ => bot_le) ?_
  intro N
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (by exact_mod_cast period_rank hp hper N) (Real.sqrt_nonneg _))

theorem rank_dichotomy {x : ℤ} (hx : 0 < x) :
    OrbitPeriodic x ↔ liminf (normRank x) atTop < ENNReal.ofReal (√2) := by
  constructor
  · intro h
    rw [(periodic_normRank h).liminf_eq]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  · contrapose!
    intro hn
    have ht : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun N : ℕ => √2-(3/2)/√(N:ℝ)) atTop (𝓝 (√2)) := by
      simpa using (tendsto_const_nhds (x := (√2:ℝ))).sub (ht.const_div_atTop (3/2))
    rw [← (ENNReal.tendsto_ofReal hlim).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [strict_rank hx hn,eventually_gt_atTop 0] with N hN hpos
    apply ENNReal.ofReal_le_ofReal
    have hgt : (0:ℝ) < √(N:ℝ) := by positivity
    have h₁ : 2*(√2)*√(N:ℝ) ≤ √(8*(N:ℝ)+9) := by
      have h₂ : 2*(√2)*√(N:ℝ) = √(8*(N:ℝ)) := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
        have he : (2:ℝ)*√2 = √8 := by
          rw [show (8:ℝ) = 4*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
          rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
        rw [he]
      rw [h₂]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [le_div_iff₀ hgt,sub_mul,div_mul_cancel₀ _ hgt.ne']
    linarith

end
end CollatzRank
