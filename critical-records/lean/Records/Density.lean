module

public import Records.ResidueCount

/-! Uniform finite discrepancy for any translated integer interval and any future string. No asymptotic parameter restrictions. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open Energy
variable {n S m X : ℕ} {t D : ℝ}

def cylinderAt (S Z Y : ℕ) (w : Bits m) (x : Bits S) :=
  (Ico Z (Z+Y)).filter (fun X => bits X (S+1+m) = extend x w)

lemma frame_parts (hn : 0 < n) (Z Y S : ℕ) (t : ℝ) (w : Bits m) :
    (frame (Energy.blank Z Y) n S t).filter (fun X => future n m X = w) =
      (univ.filter (actual n t)).biUnion (cylinderAt S Z Y w) := by
  ext X
  simp only [mem_filter,mem_frame hn,blank_iff,Nat.cast_le,← Nat.cast_add,Nat.cast_lt,
    mem_biUnion,cylinderAt,mem_Ico,read_extended,mem_univ,true_and]
  constructor
  · rintro ⟨⟨hi,hr,rfl⟩,hw⟩
    refine ⟨_,(actual_at hn hr.1).mpr hr,hi,rfl,odd_at hr.1 n,?_⟩
    rw [(time_data hr.1 n).1]
    exact hw
  rintro ⟨x,ha,hi,he,ho,hw⟩
  rw [← he] at ha
  obtain ⟨hr,hs⟩ := retained_at hn ha ho
  refine ⟨⟨hi,hr,hs⟩,?_⟩
  unfold future
  rwa [← (time_data hr.1 n).1,hs]

lemma frame_error (hn : 0 < n) (Z Y S : ℕ) (t : ℝ) (w : Bits m) :
    |(((frame (Energy.blank Z Y) n S t).filter (fun X => future n m X = w)).card:ℝ) -
      (Y:ℝ)/N m*(Band.number n S t/2^(S+1))| ≤ Band.number n S t := by
  rw [frame_parts hn,card_biUnion,Nat.cast_sum]
  · let U := univ.filter (actual n t (S := S))
    have he : Y/(N m:ℝ)*(Band.number n S t/2^(S+1)) = ∑ _ ∈ U, Y/(N (S+1+m):ℝ) := by
      rw [sum_const,nsmul_eq_mul]
      change Y/(N m:ℝ)*((U.card:ℝ)/2^(S+1)) = _
      simp only [N,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,pow_add]
      ring
    rw [he,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun i _ => cylinder_error Z Y i w)).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact le_rfl
  intro x _ y _ he
  refine Finset.disjoint_left.mpr ?_
  intro X hx hy
  exact he (((read_extended.mp (mem_filter.mp hx).2).1).symm.trans
    (read_extended.mp (mem_filter.mp hy).2).1)

theorem cylinder_discrepancy (hn : 0 < n) (Z Y : ℕ) (D t : ℝ) (w : Bits m) :
    |((portion (sample (Energy.blank Z Y) D n t) n w).card:ℝ) -
      (Y:ℝ)/N m*Band.density D n t| ≤ Band.mass D n t := by
  rw [portion,sample,by_time hn,Nat.cast_sum,Band.density,mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => frame_error hn Z Y S t w)

theorem cylinder_limit (hn : 0 < n) (Z : ℕ → ℕ) (D t : ℝ) (w : Bits m) :
    Tendsto (fun Y : ℕ =>
      ((portion (sample (Energy.blank (Z Y) Y) D n t) n w).card:ℝ)/Y)
      atTop (nhds (Band.density D n t/N m)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (Band.mass D n t/ε))] with Y hY
  have hp : (0:ℝ) < Y := (div_nonneg (Band.mass_nn D n t) hε.le).trans_lt hY
  have h₁ : Band.mass D n t < ε*Y := (div_lt_iff₀' hε).mp hY
  rw [Real.dist_eq]
  apply (mul_lt_mul_iff_left₀ hp).mp
  conv_lhs =>
    rhs
    rw [← abs_of_pos hp]
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hp.ne',
    show Band.density D n t/N m*Y = (Y:ℝ)/N m*Band.density D n t by ring]
  exact (cylinder_discrepancy hn (Z Y) Y D t w).trans_lt h₁

theorem natural_density (hn : 0 < n) (Z : ℕ → ℕ) (D t : ℝ) :
    Tendsto (fun Y : ℕ => ((sample (Energy.blank (Z Y) Y) D n t).card:ℝ)/Y)
      atTop (nhds (Band.density D n t)) := by
  simpa only [portion_zero,N,pow_zero,Nat.cast_one,div_one] using
    cylinder_limit hn Z D t (fun _ : Fin 0 => false)

end Starts

end
end Collatz.B2
