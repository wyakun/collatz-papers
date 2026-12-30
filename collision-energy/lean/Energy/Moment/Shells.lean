module

public import Energy.Clock
public import Energy.Shift.Readout

@[expose] public section

/-! Project a pair of hybrid tails to the observed trits before
estimating their Hellinger affinity. -/

namespace Energy.Binary
noncomputable section
open Finset Real

lemma slice_nn {f : Row} (hf : ∀ x, 0 ≤ f x) (k v x : ℕ) : 0 ≤ slice k v f x := by
  rw [slice]; split
  · exact hf x
  exact le_rfl

lemma slice_odd (k v x : ℕ) (f : Row) :
    slice k v (fun z => f (3*z+1)) x = slice (k+1) (3*v+1) f (3*x+1) := by
  have he : (3*x+1) % 3^(k+1) = (3*v+1) % 3^(k+1) ↔ x % 3^k = v % 3^k := by
    change 3*x+1 ≡ 3*v+1 [MOD 3^(k+1)] ↔ x ≡ v [MOD 3^k]
    rw [pow_succ']
    exact ⟨fun h => Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (h.add_right_cancel' 1),
      fun h => (h.mul_left' 3).add_right 1⟩
  simp only [slice,he]

lemma deep_slice (d k v : ℕ) :
    rowMean (d+k) (slice k v (deep d k)) = scale d * atom k v := by
  have h := congrFun (deep_coarse d k) v
  change rowMean (d+k) (slice k v (deep d k)) * 3^k = scale d * tilt k v at h
  rw [atom,← mul_div_assoc,eq_div_iff (by positivity)]
  exact h

lemma deep_slice_odd (d k v : ℕ) :
    rowMean (d+k) (slice k v (fun x => deep d (k+1) (3*x+1))) ≤
      3 * (scale d * atom (k+1) (3*v+1)) := by
  simp only [show slice k v (fun x => deep d (k+1) (3*x+1)) =
      fun x => slice (k+1) (3*v+1) (deep d (k+1)) (3*x+1) from
        funext (fun x => slice_odd k v x _)]
  rw [← deep_slice]
  exact mean_odd _ _ (slice_nn (deep_nn _ _) _ _)

lemma mean_roots (n : ℕ) {f g : Row} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    rowMean n (fun x => √(f x)*√(g x)) ≤ √(rowMean n f * rowMean n g) := by
  unfold rowMean
  apply (div_le_div_of_nonneg_right
    (Real.sum_sqrt_mul_sqrt_le _ hf hg) (by positivity : (0:ℝ) ≤ 3^n)).trans
  rw [← Real.sqrt_mul (sum_nonneg (fun x _ => hf x)),div_mul_div_comm,← sq,
    Real.sqrt_div (mul_nonneg (sum_nonneg (fun x _ => hf x)) (sum_nonneg (fun x _ => hg x))),
    Real.sqrt_sq (by positivity)]

def twin (d k x : ℕ) := √(deep d k x)*√(deep d (k+1) (3*x+1))

lemma twin_slice (d k v : ℕ) :
    rowMean (d+k) (slice k v (twin d k)) ≤
      2 * scale d * (√(atom k v) * √(atom (k+1) (3*v+1))) := by
  have he : slice k v (twin d k) = fun x =>
      √(slice k v (deep d k) x)*√(slice k v (fun z => deep d (k+1) (3*z+1)) x) := by
    funext x
    unfold slice twin
    split <;> simp
  rw [he]
  apply (mean_roots _ (slice_nn (deep_nn d k) k v)
    (slice_nn (fun x => deep_nn d (k+1) (3*x+1)) k v)).trans
  rw [deep_slice d k v]
  have hp := scale_pos d
  have ha := atom_pos k v
  have hb := atom_pos (k+1) (3*v+1)
  apply (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (deep_slice_odd d k v)
    (mul_nonneg hp.le ha))).trans
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb]
  linarith [show 0 ≤ scale d ^ 2 * atom k v * atom (k+1) (3*v+1) by positivity]

theorem twin_mean (d k : ℕ) : rowMean (d+k) (twin d k) ≤ 2 * scale d * joint k := by
  rw [← coarse_mean (d+k) k,rowMean]
  simp only [coarse,← sum_mul]
  rw [mul_div_cancel_right₀ _ (by positivity),joint,mul_sum]
  exact sum_le_sum (fun v _ => twin_slice d k v)

end
end Energy.Binary

/-! A polynomial dependence on the row and a geometric dependence
on the height shell. -/

namespace Energy.Binary
noncomputable section
open Real

def cut (k : ℕ) (z : ℝ) := if 16^k < z then z else 0

def rim (n k : ℕ) := rowMean n (fun x => cut k (pair n x))

def pen (k : ℕ) (a : ℝ) := (256*a)^2 * (1/4)^k

lemma off_size {k : ℕ} {a x y : ℝ} (hx : 0 ≤ x)
    (h : x ≤ 256*a*2^k) (hp : 16^k < x*y) :
    x*y ≤ pen k a * y^2 := by
  have h1 := pow_le_pow_left₀ hx h 2
  have h2 : x^2 ≤ pen k a * (16:ℝ)^k := by
    apply h1.trans_eq
    rw [pen,mul_pow,pow_right_comm _ k 2,mul_assoc,← mul_pow]
    norm_num
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 16^k)
  calc
    _ ≤ x*y * (x*y) := mul_le_mul_of_nonneg_left hp.le ((by positivity : (0:ℝ)<16^k).trans hp).le
    _ = x^2 * y^2 := by ring
    _ ≤ _ := by
      rw [mul_right_comm (pen k a)]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

lemma on_size {a x y r t : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hx : x^2 ≤ 128*a*r) (hy : y^2 ≤ 128*a*t) :
    x*y ≤ 128*a*(√r * √t) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow (128*a),mul_pow (√r),sq_sqrt hr,sq_sqrt ht]
  apply (mul_le_mul hx hy (sq_nonneg _) (by positivity)).trans_eq
  ring

def twoSquares (n x : ℕ) := rho n x ^ 2 + rho (n+1) (3*x+1) ^ 2

lemma cut_bound (d k x : ℕ) :
    cut k (pair (d+k) x) ≤
      pen k (scale (d+k+1)) * twoSquares (d+k) x + 128*scale (d+k+1) * twin d k x := by
  let a := scale (d+k+1)
  have ha := scale_pos (d+k+1)
  have hx := rho_nonneg (d+k) x
  have hy := rho_nonneg (d+k+1) (3*x+1)
  have ht : 0 ≤ twin d k x := by rw [twin]; positivity
  have hp : 0 ≤ pen k a := by rw [pen]; positivity
  have hm : 0 ≤ pen k a * twoSquares (d+k) x :=
    mul_nonneg hp (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hj : 0 ≤ 128 * a * twin d k x := mul_nonneg (mul_nonneg (by norm_num) ha.le) ht
  rw [cut,pair]
  split
  · rename_i h
    by_cases he : rho (d+k) x ≤ 256*a*2^k
    · exact le_add_of_le_of_nonneg ((off_size hx he h).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hp)) hj
    by_cases hf : rho (d+k+1) (3*x+1) ≤ 256*a*2^k
    · rw [mul_comm] at h ⊢
      exact le_add_of_le_of_nonneg ((off_size hy hf h).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hp)) hj
    apply le_add_of_nonneg_of_le hm
    have hs : scale (d+k) ≤ a := scale_mono (Nat.le_succ _)
    apply on_size ha.le (deep_nn d k x) (deep_nn d (k+1) (3*x+1))
    · have hw : 128 * scale (d+k) * 2^k ≤ rho (d+k) x := by
        linarith [mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 2^k),
          mul_nonneg (show 0 ≤ a from ha.le) (by positivity : (0:ℝ) ≤ 2^k)]
      exact (high_point _ _ _ hw).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by norm_num)) (deep_nn _ _ _))
    apply high_point d (k+1) (3*x+1)
    rw [pow_succ,← Nat.add_assoc]
    change 128 * a * ((2:ℝ)^k*2) ≤ _
    linarith
  exact add_nonneg hm hj

end
end Energy.Binary

/-! The height shells admit a uniform exponential rate before mixing. -/

namespace Energy.Binary
noncomputable section

lemma pair_max (n x : ℕ) : pair n x ≤ 16^(n+1) := by
  apply (mul_le_mul ((rho_le n x).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
    n.le_succ)) (rho_le (n+1) (3*x+1)) (rho_nonneg _ _) (by positivity)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma rim_zero {n k : ℕ} (h : n < k) : rim n k = 0 := by
  have he (x : ℕ) : cut k (pair n x) = 0 := by
    rw [cut,ite_eq_right (not_lt.mpr ((pair_max n x).trans
      (pow_le_pow_right₀ (by norm_num) h)))]
  rw [rim]
  simp only [he,mean_const]

lemma two_mean (n : ℕ) : rowMean n (twoSquares n) ≤ 256*scale (n+1)^2 := by
  unfold twoSquares
  rw [mean_add]
  have h1 := (collision_poly n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (scale_pos n).le (scale_mono n.le_succ) 2) (by norm_num))
  have h2 := (mean_odd (fun x => rho (n+1) x ^ 2) n (fun _ => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (collision_poly (n+1)) (by norm_num))
  apply (add_le_add h1 h2).trans_eq
  ring

def shape (k : ℕ) : ℝ := 16777216 * (1/4)^k + 256 * joint k

lemma shape_nn (k : ℕ) : 0 ≤ shape k := by
  have := joint_nn k
  unfold shape; positivity

lemma shape_fast : Fast shape :=
  ((Fast.geom (by norm_num : (0:ℝ) < 1/4) (by norm_num)).const_mul (by norm_num :
    (0:ℝ) ≤ 16777216)).add (joint_fast.const_mul (by norm_num : (0:ℝ) ≤ 256))

theorem rim_bound (n k : ℕ) : rim n k ≤ scale (n+1)^4 * shape k := by
  rcases lt_or_ge n k with h|h
  · rw [rim_zero h]
    exact mul_nonneg (by positivity) (shape_nn _)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' h
  have hp := scale_pos (d+k+1)
  have he := mean_le (d+k) (cut_bound d k)
  rw [mean_add,mean_mul,mean_mul] at he
  have hs : scale d ≤ scale (d+k+1) := scale_mono (by omega)
  have ht := (twin_mean d k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by norm_num)) (joint_nn _))
  apply (he.trans (add_le_add (mul_le_mul_of_nonneg_left (two_mean _)
    (by unfold pen; positivity)) (mul_le_mul_of_nonneg_left ht (by positivity)))).trans
  have hx := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (scale_one (d+k+1)) (by decide : 2 ≤ 4)) (joint_nn k)
  unfold shape pen
  linarith

end
end Energy.Binary

/-! Turning the shell bounds into a polynomial moment estimate. -/

namespace Energy.Binary
noncomputable section
open Filter Topology Real Finset

def higher (p : ℝ) (n : ℕ) :=
  rowMean n (fun x => pair n x ^ (1+p))

lemma cut_nn {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : 0 ≤ cut k z := by
  rw [cut]; split
  · exact hz
  exact le_rfl

lemma layer_power {p z : ℝ} (hp : 0 < p) (hz : 0 ≤ z) {n : ℕ} (h : z ≤ 16^n) :
    z^(1+p) ≤ 1+ ∑ k ∈ range n, ((16:ℝ)^p)^(k+1)*cut k z := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty,add_zero]
    rw [pow_zero] at h
    exact Real.rpow_le_one hz h (by positivity)
  | succ n ih =>
    rw [sum_range_succ,← add_assoc]
    by_cases he : z ≤ 16^n
    · exact le_add_of_le_of_nonneg (ih he) (mul_nonneg (by positivity) (cut_nn hz _))
    apply le_add_of_nonneg_of_le (add_nonneg zero_le_one
      (sum_nonneg (fun k _ => mul_nonneg (by positivity) (cut_nn hz _))))
    rw [cut,ite_eq_left (lt_of_not_ge he),rpow_add_of_nonneg hz (by norm_num) hp.le,
      rpow_one,mul_comm z]
    apply mul_le_mul_of_nonneg_right _ hz
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm p, Real.rpow_natCast_mul (by norm_num)]
    exact rpow_le_rpow hz h hp.le

lemma higher_bound {p : ℝ} (hp : 0 < p) (n : ℕ) :
    higher p n ≤ 1+scale (n+1)^4 * ∑ k ∈ range (n+1), (16^p)^(k+1)*shape k := by
  apply (mean_le n (fun x => layer_power hp (pair_nonneg n x) (pair_max n x))).trans
  rw [mean_add,mean_const]
  apply add_le_add_right
  rw [rowMean,sum_comm,Finset.sum_div,mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_sum,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left (rim_bound n k) (by positivity :
    (0:ℝ) ≤ (16^p)^(k+1))).trans_eq
  ring

lemma small_power {q : ℝ} (hq : q < 1) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ (16:ℝ)^p * q < 1 := by
  have hc : Continuous (fun p : ℝ => (16:ℝ)^p*q) :=
    (Real.continuous_const_rpow (by norm_num : (16:ℝ) ≠ 0)).mul continuous_const
  have hu : ∀ᶠ u : ℝ in 𝓝[>] 0, (16:ℝ)^u*q < 1 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds (by simpa using hq))
  have hp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hh : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  exact (hp.and (hh.and hu)).exists

theorem polynomial :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ n, higher p n ≤ C*scale (n+1)^4 := by
  obtain ⟨q,hq,h1,C,hC,h⟩ := shape_fast
  obtain ⟨p,hp,hp1,hu⟩ := small_power h1
  have hs : Summable (fun k : ℕ => (16^p)^(k+1)*shape k) := by
    apply ((summable_geometric_of_lt_one (by positivity : 0 ≤ (16:ℝ)^p*q) hu).mul_left ((16:ℝ)^p*C)).of_norm_bounded
    intro k
    have hk := shape_nn k
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (h k) (by positivity :
      (0:ℝ) ≤ (16^p)^(k+1))).trans_eq
    rw [mul_pow,pow_succ]; ring
  let S := ∑' k : ℕ, (16^p)^(k+1)*shape k
  have he (k : ℕ) : 0 ≤ (16^p)^(k+1)*shape k := mul_nonneg (by positivity) (shape_nn k)
  have hn : 0 ≤ S := tsum_nonneg he
  refine ⟨p,hp,hp1,1+S,by positivity,fun n => ?_⟩
  apply (higher_bound hp n).trans
  have hv := hs.sum_le_tsum (range (n+1)) (fun i _ => he i)
  rw [add_mul,one_mul,mul_comm S]
  exact add_le_add (one_le_pow₀ (scale_one _)) (mul_le_mul_of_nonneg_left hv (by positivity))

end
end Energy.Binary
