module

public import Energy.Increment.Weight
public import Energy.Projection.Refined

@[expose] public section

/-! Most of the projected increment mass lies on a set of small Haar
measure. Test the overlap against 1, after keeping half of the digits. -/

namespace Energy.Increment
open Real Finset
noncomputable section

lemma tower {k m : ℕ} (h : k ≤ m) (D : ℕ) (f : Row) :
    coarse m k (coarse D m f) = coarse D k f := by
  funext v
  let chi := slice k v (fun _ => (1:ℝ))
  have hc : Level m chi := slice_periodic h (fun _ => rfl) v
  have hs (g : Row) : slice k v g = fun i => chi i * g i := by
    funext i
    simp [chi,slice,ite_mul]
  rw [coarse,hs,← coarse_test D hc,coarse,hs]

def common (m : ℕ) (f : Row) := rowMean m (fun i => min 1 (f i))

lemma common_project {k m : ℕ} (h : k ≤ m) (f : Row) :
    common m f ≤ common k (coarse m k f) := by
  rw [common,← coarse_mean m k,common]
  apply mean_le
  intro v
  apply le_min
  · have he := coarse_order m k (fun i => min_le_left (1:ℝ) (f i)) v
    rwa [coarse_stable h (show Level k (fun _ => (1:ℝ)) from fun i => rfl)] at he
  exact coarse_order m k (fun i => min_le_right (1:ℝ) (f i)) v

lemma weight_project (d : ℕ) {k m : ℕ} (h : k ≤ m) :
    coarse m k (weight d m) = weight (d+(m-k)) k := by
  funext v
  unfold weight unscaled
  rw [coarse_mul,tower h,show d+(m-k)+k=d+m by omega]

lemma common_estimate (hm : Mixing) (hp : PairMoment) {K : ℝ} (hK : Uniform K) (d k : ℕ) :
    common k (weight d k) ≤ (1+K*slope) * affinity k + K*projectionError d := by
  have hs := slope_pos hm hp
  have hk := zero_le_one.trans hK.1
  have ht (v : ℕ) : min 1 (weight d k v) ≤
      (1+K*slope)*√(tilt k v) + K*|unscaled d k v - slope*tilt k v| := by
    have ha := tilt_nonneg k v
    have hu := sq_sqrt ha
    have hx := sqrt_nonneg (tilt k v)
    rcases le_total 1 (√(tilt k v)) with h|h
    · exact (min_le_left _ _).trans (le_add_of_le_of_nonneg
        (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (mul_nonneg hk hs.le)) h)
        (by positivity))
    have hy : tilt k v ≤ √(tilt k v) := by nlinarith
    have hv := le_abs_self (unscaled d k v - slope*tilt k v)
    have hb := mul_le_mul_of_nonneg_left (hK.2.2 (d+k)) (unscaled_nn d k v)
    apply (min_le_right _ _).trans
    rw [weight,mul_comm]
    linarith [mul_le_mul_of_nonneg_left hv hk,mul_le_mul_of_nonneg_left hy (mul_nonneg hk hs.le)]
  apply (mean_le k ht).trans
  rw [mean_add,mean_mul,mean_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (projected_wave hm hp d k) hk)

lemma rapid_mid {f : ℕ → ℝ} (hf : Rapid f) : Rapid (fun n => f (n/2)) := by
  intro k
  obtain ⟨C,hC,h⟩ := hf k
  refine ⟨C * 2^k,by positivity,fun n => ?_⟩
  have h0 : scale n ≤ scale (n/2) * 2 := by
    have hi : n ≤ n/2*2+1 := by omega
    have he : (n:ℝ) ≤ ((n/2:ℕ):ℝ)*2+1 := by exact_mod_cast hi
    unfold scale
    linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (scale_pos n).le h0 k)
    (abs_nonneg _)).trans
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

lemma below_tail {f : ℕ → ℝ} (hf : Rapid f) {m n : ℕ} (h : m ≤ n) :
    f n ≤ tail f m := by
  have h' := hf.sum_block m (n-m+1)
  have he := single_le_sum (f := fun i => |f (m+i)|) (fun i _ => abs_nonneg _)
    (show n-m ∈ range (n-m+1) from mem_range.mpr (Nat.lt_succ_self _))
  rw [Nat.add_sub_of_le h] at he
  exact (le_abs_self _).trans (he.trans h')

def small (K : ℝ) (m : ℕ) :=
  (1+K*slope) * affinity (m/2) + K*tail projectionError (m/2)

lemma small_rapid (hm : Mixing) (hp : PairMoment) (K : ℝ) : Rapid (small K) := by
  have hf : Fast affinity := ⟨99/100,by norm_num,by norm_num,2,by norm_num,affinity_decay⟩
  have ha := hf.rapid (fun n => mean_nonneg _ fun _ => sqrt_nonneg _)
  exact rapid_mid ((ha.mul_left _).add ((projection_rapid hm hp).absoluteTail.mul_left _))

theorem concentrated (hm : Mixing) (hp : PairMoment) {K : ℝ} (hK : Uniform K) (d m : ℕ) :
    common m (weight d m) ≤ small K m := by
  apply (common_project (Nat.div_le_self m 2) _).trans
  rw [weight_project d (Nat.div_le_self m 2)]
  exact (common_estimate hm hp hK _ _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (below_tail (projection_rapid hm hp) (by omega : m/2 ≤ d+(m-m/2)))
      (zero_le_one.trans hK.1)))

end
end Energy.Increment
