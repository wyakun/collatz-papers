module
public import Crossings.Applications.ParameterBudget
public import Crossings.Finite.Collision
public import Crossings.Finite.Weights

/-! Recovering the surviving measure by increasing the arity instead
of the parameter budget. The auxiliary lists in the upper bound are
only used to label levels. The tests themselves need no parameters. -/
@[expose] public section
noncomputable section
namespace Crossings.Finite
open Finset Filter Geometry MeasureTheory External
open scoped Classical Topology
variable {U : Ultrafilter ℕ} {x N : ℕ → ℕ} {a b : ℕ → ℝ} {A D : ℝ}
    {C : Format} {k s L : ℕ} {δ β : ℝ}

theorem Mode.weighted_bound (mode : Mode) (f : FullFormat C) (four : 4 ≤ C.M)
    {u n : ℕ} {l r : ℝ} (h : Band u n l r) (hb : 0 ≤ β) (B : Finset ℂ)
    (cap : B.card ≤ L) (pd : 0 < δ) (ud : δ ≤ 1) (k s : ℕ) :
    δ^L * (best s (mode.count k C u n l r β) : ℝ) ≤
      (((levels l r).card:ℝ) - (blocked u n l r β B).card + δ*(levels l r).card)^k := by
  have few := exactCount_few k f four u n l r β B ∅
  have le := (best_le _ (s:=s) (B:=∅) (by simp)).trans (mode.sandwich k C ∅ h hb).2
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (pow_nonneg pd.le L)).trans ?_
  exact weighted_tuples (E:=blocked u n l r β B) (filter_subset _ _)
    (Exact C ∅ u n β) (fun v hv g => (few v hv g).trans cap) pd ud

variable (mode : Mode) (W : Window U (size N) N x)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))
    (lo : Ends U N a A) (hi : Ends U N b D)
include W band lo hi

theorem Mode.weighted_inner (f : FullFormat C) (four : 4 ≤ C.M)
    (pd : 0 < δ) (ud : δ ≤ 1)
    {B : ℕ → Finset ℂ} (cap : ∀ n, (B n).card ≤ L)
    {K : Set ℝ} (c : IsCompact K) (sub : K ⊆ W.band ∩ Set.Ioo A D)
    (lists : ∀ h ∈ K, ∃ z : ℕ → ℚ, ShadowValue W h z ∧ ∀ n, (z n:ℂ) ∈ B n)
    {r : ℝ} (lt : r < volume.real K) (k s : ℕ) :
    δ^L * mode.inner U k C x N a b s ≤
      ((D-A)/Real.log 2 - r/Real.log 2 + δ*((D-A)/Real.log 2))^k := by
  apply le_of_tendsto ((mode.inner_lim W band k s C).const_mul (δ^L))
  filter_upwards [self_mem_nhdsWithin] with β pb
  have t := levels_lim W band lo hi
  refine le_of_tendsto_of_tendsto ((mode.F_lim W band k s C β).const_mul (δ^L))
    (((t.sub_const (r/Real.log 2)).add (t.const_mul δ)).pow k) ?_
  filter_upwards [band,blocked_lower lo hi c sub lists pb lt,W.grow_pos] with n h bl g
  let T := levels (a n) (b n)
  let E := blocked (x n) (N n) (a n) (b n) β (B n)
  have le : (E.card:ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have nn : 0 ≤ (T.card:ℝ) - E.card + δ*T.card :=
    add_nonneg (sub_nonneg.mpr le) (by positivity)
  have bound := mode.weighted_bound f four h (le_of_lt pb) (B n) (cap n) pd ud k s
  unfold Mode.rate
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right bound (pow_pos g k).le).trans ?_
  rw [← div_pow]
  refine pow_le_pow_left₀ (div_nonneg nn g.le) ?_ k
  rw [add_div,sub_div,mul_div_assoc]
  exact add_le_add_left (sub_le_sub_left bl.le _) _

/-- The multiplicative loss is independent of arity and parameter count. -/
theorem Mode.arity_bound (f : FullFormat C) (four : 4 ≤ C.M) (ad : A < D)
    {t : ℝ} (gt : volume.real (W.G W.Shadow ∩ Set.Ioo A D) / Real.log 2 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ k s : ℕ, c * mode.inner U k C x N a b s ≤ t^k := by
  have left := ends_mono W (bit_min_lim W) lo (band.mono fun _ h => h.1)
  have right := ends_mono W hi (bit_end_lim W) (band.mono fun _ h => h.2.2)
  let E := W.removed W.Shadow ∩ Set.Ioo A D
  let G := W.G W.Shadow ∩ Set.Ioo A D
  have split : volume.real G + volume.real E = D-A :=
    W.volume_split W.Shadow left ad.le right
  have sub : E ⊆ W.band := Set.inter_subset_left.trans (W.removed_subset _)
  have fin : volume E ≠ ⊤ := measure_ne_top_of_subset sub W.band_finite
  have ms : MeasurableSet E :=
    (W.removed_open W.Shadow).measurableSet.inter measurableSet_Ioo
  let u := (t * Real.log 2 - volume.real G) / 4
  have pu : 0 < u := div_pos (sub_pos.mpr ((div_lt_iff₀ log_two_pos).mp gt)) (by norm_num)
  let δ := min 1 (u / (D-A))
  have w := sub_pos.mpr ad
  have pd : 0 < δ := lt_min zero_lt_one (div_pos pu w)
  have cost : δ * (D-A) ≤ u := (le_div_iff₀ w).mp (min_le_right _ _)
  obtain ⟨K,hK,c,l⟩ := compact_loss ms fin pu
  obtain ⟨L,B,hc,lists⟩ := W.common.finite_list (hK.trans Set.inter_subset_left) c
  have le : volume.real K ≤ volume.real E := measureReal_mono hK fin
  rw [measureReal_sdiff hK c.measurableSet fin] at l
  refine ⟨δ^L,pow_pos pd L,fun k s => ?_⟩
  have bd := mode.weighted_inner W band lo hi f four pd (min_le_left _ _) hc c
    (fun _ y => ⟨sub (hK y),(hK y).2⟩) lists (sub_lt_self _ pu) k s
  rw [← sub_div,← mul_div_assoc,← add_div] at bd
  refine bd.trans (pow_le_pow_left₀ ?_ ?_ k)
  · exact div_nonneg (by linarith [show 0 ≤ volume.real G from measureReal_nonneg, mul_nonneg pd.le w.le]) log_two_pos.le
  · rw [div_le_iff₀ log_two_pos]
    have su : 4*u = t * Real.log 2 - volume.real G := by unfold u; ring
    linarith

/-- Even the zero-parameter counts recover the exact measure. Each
arity has its own finite budget, fixed before taking the window limit. -/
theorem arity_limit (st : Schlickewei)
    (np : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K], NewtonPuiseux K)
    (f : FullFormat C) (four : 4 ≤ C.M) (ad : A < D) (p : ℕ → ℕ) :
    Tendsto (fun k : ℕ => (mode.inner U k C x N a b (p k)) ^ (k:ℝ)⁻¹) atTop
      (𝓝 (volume.real (W.G W.Shadow ∩ Set.Ioo A D) / Real.log 2)) := by
  let g := volume.real (W.G W.Shadow ∩ Set.Ioo A D) / Real.log 2
  have nn : 0 ≤ g := div_nonneg measureReal_nonneg log_two_pos.le
  apply tendsto_order.mpr
  constructor
  · intro r hr
    filter_upwards [eventually_gt_atTop 0] with k hk
    have low : g^k ≤ mode.inner U k C x N a b (p k) :=
      le_of_tendsto (optimal_count st np W mode hk f band lo hi ad).2 (by
        filter_upwards [eventually_ge_atTop (p k)] with s hs
        exact mode.inner_anti W band k C hs)
    have e := Real.rpow_le_rpow (pow_nonneg nn k) low (inv_nonneg.mpr (Nat.cast_nonneg k))
    rw [Real.pow_rpow_inv_natCast nn hk.ne'] at e
    exact hr.trans_le e
  · intro t ht
    obtain ⟨r,gr,rt⟩ := exists_between ht
    obtain ⟨c,pc,bd⟩ := mode.arity_bound W band lo hi f four ad gr
    have pr : 0 < r := nn.trans_lt gr
    have pt := pr.trans rt
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_pos pr pt).le ((div_lt_one pt).mpr rt)
    filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds pc)] with k hk he
    rw [div_pow,div_lt_iff₀ (pow_pos pt k)] at he
    have lt := lt_of_mul_lt_mul_left ((bd k (p k)).trans_lt he) pc.le
    have e := Real.rpow_lt_rpow (mode.inner_nonneg W band k (p k) C) lt
      (inv_pos.mpr (Nat.cast_pos.mpr hk))
    rwa [Real.pow_rpow_inv_natCast pt.le hk.ne'] at e

omit W band lo hi in
/-- For positive tolerance, enough coordinates force a collision,
independently of the choice of common parameters. -/
theorem Mode.arity_zero (f : FullFormat C) (four : 4 ≤ C.M)
    {u n : ℕ} {l r : ℝ} (h : Band u n l r) (hb : 0 < β)
    (enough : Real.log 4 ≤ L * β) (large : L < k) (P : Finset ℂ) :
    mode.count k C u n l r β P = 0 := by
  obtain ⟨R,b,c⟩ := radius_exists n hb enough
  obtain ⟨B,hB,e⟩ := cover_by_centres u n l r h b c
  apply Nat.eq_zero_of_le_zero
  refine (mode.sandwich k C P h hb.le).2.trans (Nat.le_of_eq ?_)
  rw [exactCount,number,card_eq_zero,eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hv,ex⟩ := mem_filter.mp hv
  have le := (exactCount_few k f four u n l r β B P v hv ex).trans hB
  rw [e,filter_true_of_mem (fun i _ => mem_tuples.mp hv i),card_univ,Fintype.card_fin] at le
  exact large.not_ge le

omit lo hi in
theorem Mode.reverse_arity (f : FullFormat C) (four : 4 ≤ C.M) (p : ℕ → ℕ) :
    ∀ β : ℝ, 0 < β → ∀ᶠ k in atTop, mode.F U k C x N a b (p k) β = 0 := by
  intro β hb
  obtain ⟨L,hL⟩ := (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Real.log 4 / β))).exists
  filter_upwards [eventually_gt_atTop L] with k hk
  refine tendsto_nhds_unique (mode.F_lim W band k (p k) C β) (tendsto_const_nhds.congr' ?_)
  filter_upwards [band] with n bn
  obtain ⟨P,_,e⟩ := best_attained (p k) (mode.count k C (x n) (N n) (a n) (b n) β)
  rw [Mode.rate,← e,mode.arity_zero f four bn hb ((div_le_iff₀ hb).mp hL) hk,
    Nat.cast_zero,zero_div]

end Crossings.Finite
