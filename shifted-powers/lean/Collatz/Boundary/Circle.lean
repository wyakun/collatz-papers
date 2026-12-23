module

public import Collatz.Boundary.Density
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Real

noncomputable section

variable {a : ℕ → ℝ} {R r : ℝ} {z w : ℂ}

/-- Power series with the observation clock starting at one. -/
def gf (a : ℕ → ℝ) (z : ℂ) := ∑' n : ℕ, (a (n+1):ℂ) * z^(n+1)
def Converges (a : ℕ → ℝ) (z : ℂ) := Summable fun n : ℕ => (a (n+1):ℂ) * z^(n+1)
def Singular (F : ℂ → ℂ) (R : ℝ) (z : ℂ) :=
  ¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, ‖w‖ < R → g w = F w

def Circle (a : ℕ → ℝ) (R : ℝ) :=
  (∀ z : ℂ, ‖z‖ < R → Converges a z ∧ AnalyticAt ℂ (gf a) z) ∧
  (∀ z : ℂ, R < ‖z‖ → ¬Converges a z) ∧
  (∀ z : ℂ, ‖z‖ = R → Singular (gf a) R z)

lemma term_bound (a : ℕ → ℝ) (n : ℕ) (h : ‖w‖ ≤ ‖z‖) :
    ‖(a (n+1):ℂ) * w^(n+1)‖ ≤ ‖(a (n+1):ℂ) * z^(n+1)‖ := by
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  gcongr

lemma Converges.mono (h : Converges a z) (hw : ‖w‖ ≤ ‖z‖) : Converges a w :=
  Summable.of_norm_bounded (Summable.norm h) (fun n => term_bound a n hw)

lemma Converges.analytic (h : Converges a z) (hw : ‖w‖ < ‖z‖) : AnalyticAt ℂ (gf a) w := by
  have ho : IsOpen {v : ℂ | ‖v‖ < ‖z‖} := isOpen_lt continuous_norm continuous_const
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun (n : ℕ) (v : ℂ) => (a (n+1):ℂ) * v^(n+1))
    (Summable.norm h) (fun _ => by fun_prop) ho
    (fun n _ hv => term_bound a n (le_of_lt hv))).analyticOnNhd ho w hw

lemma Converges.continuous (h : Converges a z) :
    ContinuousOn (gf a) {v : ℂ | ‖v‖ ≤ ‖z‖} :=
  continuousOn_tsum (f := fun (n : ℕ) (v : ℂ) => (a (n+1):ℂ) * v^(n+1))
    (fun _ => by fun_prop) (Summable.norm h) (fun n _ hv => term_bound a n hv)

lemma Converges.euler (h : Converges a z) (hw : ‖w‖ < ‖z‖) :
    w * deriv (gf a) w =
      ∑' n : ℕ, (a (n+1):ℂ) * ((n:ℂ)+1) * w^(n+1) := by
  have ho : IsOpen {v : ℂ | ‖v‖ < ‖z‖} := isOpen_lt continuous_norm continuous_const
  have ht := Complex.hasSum_deriv_of_summable_norm
    (F := fun (n : ℕ) (v : ℂ) => (a (n+1):ℂ) * v^(n+1))
    (Summable.norm h) (fun _ => by fun_prop) ho
    (fun n _ hv => term_bound a n (le_of_lt hv)) (z := w) hw
  refine (ht.mul_left w).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [((hasDerivAt_pow (n+1) w).const_mul (a (n+1):ℂ)).deriv,Nat.add_sub_cancel,
    Nat.cast_add,Nat.cast_one,pow_succ]
  ring

lemma circle_of (hp : 0 < R) (hc : ∀ z : ℂ, ‖z‖ < R → Converges a z)
    (hs : ∀ z : ℂ, ‖z‖ = R → Singular (gf a) R z) : Circle a R := by
  refine ⟨?_,?_,hs⟩
  · intro w hw
    obtain ⟨r,hr,hR⟩ := exists_between hw
    have he : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,norm_of_nonneg ((norm_nonneg _).trans hr.le)]
    exact ⟨hc w hw,(hc r (he.trans_lt hR)).analytic (hr.trans_eq he.symm)⟩
  · intro w hw h
    have he : ‖(R:ℂ)‖ = R := by rw [Complex.norm_real,norm_of_nonneg hp.le]
    exact hs _ he ⟨gf a,h.analytic (he.trans_lt hw),Eventually.of_forall fun _ _ => rfl⟩

lemma approaching (z : ℂ) : Tendsto (fun r : ℝ => (r:ℂ)*z) (𝓝[<] 1) (𝓝 z) := by
  simpa using (((Complex.continuous_ofReal.tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))).mul_const z)

lemma radial_in (hz : ‖z‖ = R) (hp : 0 < R) {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    ‖(r:ℂ)*z‖ < R := by
  rw [norm_mul,Complex.norm_real,norm_of_nonneg hr.1.le,hz]
  exact mul_lt_of_lt_one_left hp hr.2

lemma directions (hz : ‖z‖ = R) {ε : ℝ} (he : 0 < ε) :
    ∃ j : ℕ, dist ((R:ℂ)*direction j) z < ε := by
  obtain ⟨v,hv,hv',heq⟩ := polar_phase z
  rw [hz] at heq
  have hc := (continuous_const (y := (R:ℂ))).mul (continuous_character 1)
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := v)) ε he
  obtain ⟨j,hj⟩ := phase_approx hv hv' hδ
  refine ⟨j,?_⟩
  rw [direction_phase,← heq]
  exact ht hj

def UnboundedAt (F : ℂ → ℂ) (R : ℝ) (z : ℂ) :=
  ∀ ε > (0:ℝ), ∀ M : ℝ, ∃ w : ℂ, ‖w‖ < R ∧ dist w z < ε ∧ M < ‖F w‖

lemma dense_large {F : ℂ → ℂ} {m : ℝ → ℝ} (hp : 0 < R)
    (hm : Tendsto m (𝓝[<] 1) (𝓝 0))
    (ht : ∀ j, ∃ c : ℂ, c ≠ 0 ∧ Tendsto
      (fun r : ℝ => (m r:ℂ) * F (r * ((R:ℂ)*direction j))) (𝓝[<] 1) (𝓝 c))
    (hz : ‖z‖ = R) : UnboundedAt F R z := by
  intro ε he M
  obtain ⟨j,hj⟩ := directions hz (half_pos he)
  obtain ⟨c,hc,ht⟩ := ht j
  let v := (R:ℂ)*direction j
  have hv : ‖v‖ = R := by
    rw [show v = _ from rfl,norm_mul,norm_direction,mul_one,Complex.norm_real,norm_of_nonneg hp.le]
  have hl : Tendsto (fun r => ‖(m r:ℂ)‖ * M) (𝓝[<] 1) (𝓝 0) := by
    simpa using (((Complex.continuous_ofReal.tendsto 0).comp hm).norm.mul_const M)
  have hh := hl.eventually_lt ht.norm (norm_pos_iff.mpr hc)
  obtain ⟨r,hr,ha,hb⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).and
    (((Metric.tendsto_nhds.mp (approaching v)) _ (half_pos he)).and hh)).exists
  refine ⟨_,radial_in hv hp hr,(dist_triangle _ v z).trans_lt ?_,?_⟩
  · exact (add_lt_add ha hj).trans_eq (add_halves ε)
  · rw [norm_mul] at hb
    exact lt_of_mul_lt_mul_left hb (norm_nonneg _)

lemma UnboundedAt.no_limit {F g : ℂ → ℂ} (h : UnboundedAt F R z) (hg : ContinuousAt g z)
    (he : ∀ᶠ w in 𝓝 z, ‖w‖ < R → g w = F w) : False := by
  have hb := hg.norm.eventually (gt_mem_nhds (lt_add_one ‖g z‖))
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (he.and hb)
  obtain ⟨w,hw,ha,hl⟩ := h ε hε (‖g z‖+1)
  obtain ⟨ha',hb'⟩ := hs (Metric.mem_ball.mpr ha)
  rw [← ha' hw] at hl
  exact (not_lt.mpr hl.le) hb'

lemma UnboundedAt.singular {F : ℂ → ℂ} (h : UnboundedAt F R z) : Singular F R z := by
  rintro ⟨g,hg,he⟩
  exact h.no_limit hg.continuousAt he

lemma UnboundedAt.singular_deriv {F : ℂ → ℂ} (h : UnboundedAt (deriv F) R z) :
    Singular F R z := by
  rintro ⟨g,hg,he⟩
  apply h.no_limit hg.deriv.continuousAt
  filter_upwards [eventually_eventually_nhds.mpr he] with w hw hw'
  exact Filter.EventuallyEq.deriv_eq ((hw.and (continuous_norm.continuousAt.eventually
    (gt_mem_nhds hw'))).mono fun v hv => hv.1 hv.2)

end

end Collatz.Boundary
