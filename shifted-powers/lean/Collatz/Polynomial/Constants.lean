module

public import Collatz.Polynomial.Ratios
public import Collatz.Local.Haar

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

open MeasureTheory

variable {t k K c e : ℕ} {a : R} {f : R[X]}

/-- The labels give (c,e) for a critical ball and the fixed
image depth in the first component for an ordinary ball. -/
structure Partition (f : R[X]) where
  cells : Finset (ℕ × R)
  data : (ℕ × R) → ℕ × ℕ
  disjoint : ∀ x, ∃! b, b ∈ cells ∧ Agree b.1 x b.2
  regular : ∀ b ∈ cells, b.2 ∉ Critical f →
    (∀ y, Agree b.1 y b.2 → y ∉ Critical f) ∧
      0 < (data b).1 ∧ Zoom f.eval b.2 b.1 (data b).1
  exceptional : ∀ b ∈ cells, b.2 ∈ Critical f →
    Charts f b.2 b.1 (data b).1 (data b).2

theorem partition_exists (hf : 0 < f.natDegree) : Nonempty (Partition f) := by
  obtain ⟨s,hs,hu,-⟩ := parameter_balls hf
  have hall : ∀ b ∈ s, ∃ z : ℕ × ℕ,
      (b.2 ∉ Critical f → (∀ y, Agree b.1 y b.2 → y ∉ Critical f) ∧
        0 < z.1 ∧ Zoom f.eval b.2 b.1 z.1) ∧
      (b.2 ∈ Critical f → Charts f b.2 b.1 z.1 z.2) := by
    intro b hb
    rcases hs b hb with ⟨h,m,hm,hz⟩|⟨h,c,e,hc⟩
    · exact ⟨(m,0),fun _ => ⟨h,hm,hz⟩,fun hx => False.elim (h _ (.refl ..) hx)⟩
    exact ⟨(c,e),fun hx => False.elim (hx h),fun _ => hc⟩
  choose! D hD using hall
  exact ⟨s,D,hu,fun b hb => (hD b hb).1,fun b hb => (hD b hb).2⟩

theorem Partition.averages (p : Partition f) {G : R → ℝ} (h : Reads t G) :
    (∑ b ∈ p.cells, avg G t b.1 b.2) = avg G t 0 0 := by
  have hi : Integrable G uniform2 :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let H (b : ℕ × R) := (cyl b.1 b.2).indicator G
  have hh (x) : ∑ b ∈ p.cells, H b x = G x := by
    obtain ⟨b,⟨hb,hx⟩,hu⟩ := p.disjoint x
    rw [sum_eq_single_of_mem b hb]
    · exact Set.indicator_of_mem (show x ∈ cyl b.1 b.2 from hx) G
    intro z hz hn
    exact Set.indicator_of_notMem (fun he => hn (hu z ⟨hz,he⟩)) G
  calc
    _ = ∑ b ∈ p.cells, ∫ y, H b y ∂uniform2 := by
      apply sum_congr rfl
      intro b _
      rw [← haar_grid h,← integral_indicator (cyl_meas ..)]
    _ = _ := by
      rw [← integral_finsetSum _ (fun b _ => hi.indicator (cyl_meas b.1 b.2))]
      change ∫ x, ∑ b ∈ p.cells, H b x ∂uniform2 = _
      simp_rw [hh]
      exact uniform_grid h

/-- Contribution from one branch of the critical shell of index k. -/
def partRatio (f : R[X]) (a : R) (d : Condition) (c e k i : ℕ) :=
  jointCoeff d (f.eval (branch a k i)) (k+1+e) (indexDepth f a c e k)

/-- Sum over the equal subballs at the same valuation. -/
def layerRatio (f : R[X]) (a : R) (d : Condition) (c e k : ℕ) :=
  ∑ i ∈ range (2^e), partRatio f a d c e k i

def dominated (f : R[X]) (a : R) (d : Condition) (K e : ℕ) :=
  ∀ i, Controlled K (fun k t =>
    (denom d t)⁻¹ * massAt f d (k+1+e) (branch a k i) t)

theorem Charts.part_limit (hc : Charts f a K c e) (d : Condition)
    (hk : K ≤ k) (i : ℕ) :
    Tendsto (fun t => (denom d t)⁻¹ * massAt f d (k+1+e) (branch a k i) t) atTop
      (𝓝 (partRatio f a d c e k i)) := by
  simpa only [div_eq_inv_mul,partRatio,indexDepth] using (hc.chart k hk i).ratio (depth_pos _ _ _ _ _) d

theorem Charts.series {d : Condition} (hc : Charts f a K c e)
    (h : dominated f a d K e) :
    Summable (fun j => layerRatio f a d c e (K+j)) ∧
    Tendsto (fun t => massAt f d K a t / denom d t) atTop
      (𝓝 (∑' j, layerRatio f a d c e (K+j))) := by
  have aux (i : ℕ) : Summable (fun j => partRatio f a d c e (K+j) i) := by
    obtain ⟨g,hg,hb⟩ := h i
    have hs : Summable (fun j => g (K+j)) :=
      ((summable_nat_add_iff K).mpr hg).congr fun j => by rw [add_comm j]
    refine Summable.of_norm_bounded hs (fun j =>
      le_of_tendsto (hc.part_limit d (Nat.le_add_right K j) i).norm ?_)
    exact hb.mono fun _ ht => ht _ (by omega)
  constructor
  · unfold layerRatio
    generalize 2^e = n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [sum_range_succ]
      exact ih.add (aux _)
  have hh := sum_charts_limit (K := K) (e := e)
    (G := fun k i t => (denom d t)⁻¹ * massAt f d (k+1+e) (branch a k i) t)
    (v := partRatio f a d c e) (fun t => scaled_layers f d K e a t _)
    (fun _ hk i => hc.part_limit d hk i) h
  simpa only [div_eq_inv_mul,layerRatio] using hh

lemma Charts.inactive_control (hc : Charts f a K c e)
    (hx : ¬Admissible (f.eval a)) : dominated f a safe K e := by
  obtain ⟨m,hm⟩ := not_forall.mp hx
  intro i
  let T := fun k t => (denom safe t)⁻¹ * massAt f safe (k+1+e) (branch a k i) t
  let g := fun k => if k < m then ‖partRatio f a safe c e k i‖ + 1 else 0
  have hs : Summable g := summable_of_ne_finset_zero (s := range m)
    (fun k hk => ite_eq_right (mt mem_range.mpr hk))
  have hu : ∀ᶠ t in atTop, ∀ k ∈ range m, K ≤ k → ‖T k t‖ ≤ g k := by
    apply (eventually_all_finset _).mpr
    intro k hk
    by_cases h : K ≤ k
    · filter_upwards [(hc.part_limit safe h i).norm.eventually
        (Iio_mem_nhds (lt_add_one _))] with t ht _
      rw [show g k = _ from ite_eq_left (mem_range.mp hk)]
      exact le_of_lt ht
    simp [h]
  refine ⟨g,hs,?_⟩
  filter_upwards [hu,eventually_ge_atTop m] with t ht ht' k hk
  by_cases hl : k < m
  · exact ht k (mem_range.mpr hl) hk
  have hy : Agree m (branch a k i) a := by
    rw [branch_eq]
    exact (agree_add _ _ _).mono (le_of_not_gt hl)
  have h0 : massAt f safe (k+1+e) (branch a k i) t = 0 := by
    have hr := avg_parent (reads_poly f safe t) (fun z => obs_nonneg safe t (f.eval z))
      (show m ≤ k+1+e by omega) hy
    change massAt _ _ _ _ _ ≤ massAt _ _ _ _ _ at hr
    rw [zero_of_failed ht' hm] at hr
    exact le_antisymm hr (massAt_nonneg ..)
  simp only [h0,mul_zero,norm_zero,g,ite_eq_right hl,le_refl]

namespace Partition

variable {d : Condition}

def branchSum (p : Partition f) (d : Condition) (b : ℕ × R) (j : ℕ) :=
  layerRatio f b.2 d (p.data b).1 (p.data b).2 (b.1+j)

/-- The exceptional cells use a series over valuations. Each fixed
cell uses its own prefix and the exact mass of its parameter ball. -/
def term (p : Partition f) (d : Condition) (b : ℕ × R) :=
  if b.2 ∈ Critical f then ∑' j, p.branchSum d b j
  else jointCoeff d (f.eval b.2) b.1 (p.data b).1

def constant (p : Partition f) (d : Condition) := ∑ b ∈ p.cells, p.term d b

def Converges (p : Partition f) (d : Condition) :=
  ∀ b ∈ p.cells, b.2 ∈ Critical f → Summable (p.branchSum d b)

theorem compute (p : Partition f)
    (h : ∀ b ∈ p.cells, b.2 ∈ Critical f → dominated f b.2 d b.1 (p.data b).2) :
    p.Converges d ∧ Tendsto (fun t => massAt f d 0 0 t / denom d t)
      atTop (𝓝 (p.constant d)) := by
  refine ⟨fun b hb ha => ((p.exceptional b hb ha).series (h b hb ha)).1,?_⟩
  have hl (b) (hb : b ∈ p.cells) :
      Tendsto (fun t => massAt f d b.1 b.2 t / denom d t) atTop (𝓝 (p.term d b)) := by
    rw [term]
    split
    next ha => exact ((p.exceptional b hb ha).series (h b hb ha)).2
    next ha =>
      obtain ⟨-,hn,hz⟩ := p.regular b hb ha
      exact hz.ratio hn d
  refine (tendsto_finsetSum p.cells hl).congr (fun t => ?_)
  rw [← sum_div]
  exact congrArg (· / denom d t) (p.averages (reads_poly f d t))

/-- The survival coefficient, with a zero contribution from every
nonviable prefix. This works for any of the indicated partitions. -/
theorem survival_constant {g : ℤ[X]} (hg : Starts g) (p : Partition (lift2 g))
    (hr : (regularSet (lift2 g)).Nonempty) {b : R → ℝ} (hb : Frequencies (lift2 g) b)
    (hs : ∀ a ∈ active (lift2 g), threshold (b a) < kappa (lift2 g) a) :
    p.Converges safe ∧ 0 < p.constant safe ∧
    Tendsto (fun t => actual g safe t / survival 2 t) atTop (𝓝 (p.constant safe)) := by
  have hd (z) (hz : z ∈ p.cells) (hx : z.2 ∈ Critical (lift2 g)) :
      dominated (lift2 g) z.2 safe z.1 (p.data z).2 := by
    have hc := p.exceptional z hz hx
    by_cases h : Admissible ((lift2 g).eval z.2)
    · have ha : z.2 ∈ active (lift2 g) := ⟨hx,h⟩
      exact (hc.strict_weights hg.nonconstant h (hb _ ha) (hs _ ha)).control
        hc hg.nonconstant safe
    exact hc.inactive_control h
  obtain ⟨hsum,hl⟩ := p.compute hd
  obtain ⟨x,hx,ha⟩ := hr
  refine ⟨hsum,hasRatio_pos hl hx (fun _ => ha),hl.congr' ?_⟩
  exact hg.transfer.mono fun _ h => by simp only [h safe,denom]

/-- The endpoint coefficient includes every prefix, with no viability
or frequency restriction. -/
theorem endpoint_constant {g : ℤ[X]} (hg : Starts g) (p : Partition (lift2 g))
    (hm : ∀ a ∈ Critical (lift2 g), mult (lift2 g) a = 2) :
    p.Converges high ∧ 0 < p.constant high ∧
    Tendsto (fun t => actual g high t / endpoint 2 t) atTop (𝓝 (p.constant high)) := by
  have hd (z) (hz : z ∈ p.cells) (hx : z.2 ∈ Critical (lift2 g)) :
      dominated (lift2 g) z.2 high z.1 (p.data z).2 :=
    (simple_weights hg.nonconstant (hm _ hx) z.1 (p.data z).1 (p.data z).2).control
      (p.exceptional z hz hx) hg.nonconstant high
  obtain ⟨hsum,hl⟩ := p.compute hd
  obtain ⟨K,c,e,hc⟩ := charts hg.nonconstant 0
  refine ⟨hsum,hasRatio_pos hl (hc.regular K le_rfl 0 _ (.refl ..)) (by simp),hl.congr' ?_⟩
  exact hg.transfer.mono fun _ h => by simp only [h high,denom]

end Partition

theorem jointCoeff_safe (x : R) (k n : ℕ) :
    jointCoeff safe x k n =
      if Good x n then
        (Bridge.density slope / (D₂*A₂)) * (1/2^k) *
        ((Z slope)⁻¹)^weight x n / B slope ^ n *
        Bridge.standard.flip.U (start n (weight x n))
      else 0 := by
  rw [jointCoeff,coefficient,base,fromLeft,price_eq (weight_le ..),inv_pow]
  simp only [Usable,forall_const]
  split <;> ring

theorem jointCoeff_high (x : R) (k n : ℕ) :
    jointCoeff high x k n =
      (Bridge.density slope * (1-rho 2 slope) / D₂) * (1/2^k) *
        ((Z slope)⁻¹)^weight x n / B slope ^ n := by
  rw [jointCoeff,ite_eq_left (by simp [Usable]),coefficient,base,
    ShiftComparison.endCoeff,fromLeft,price_eq (weight_le ..),inv_pow,div_div_eq_mul_div]
  ring

end

end Collatz.Local
