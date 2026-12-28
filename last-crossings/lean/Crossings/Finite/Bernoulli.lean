module
public import Crossings.Finite.Small
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Product bounds and the strong law on any probability space
carrying the independent bits in Proposition 6.3. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p κ : ℝ} {X : ℕ → Ω → Fin 2}

structure Bernoulli (μ : Measure Ω) (X : ℕ → Ω → Fin 2) (p : ℝ) : Prop where
  meas : ∀ i, Measurable (X i)
  independent : iIndepFun X μ
  odd : ∀ i, μ.real {ω | X i ω = 1} = p

def piece (X : ℕ → Ω → Fin 2) (i L : ℕ) (ω : Ω) : Bits L :=
  fun j => X (i+j.val) ω

theorem Bernoulli.fiber (h : Bernoulli μ X p) (i : ℕ) (b : Fin 2) :
    μ.real {ω | X i ω = b} = if b = 1 then p else 1-p := by
  by_cases hb : b=1
  · simpa [hb] using h.odd i
  have e : {ω | X i ω = b} = {ω | X i ω = 1}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_compl_iff]
    omega
  rw [e,measureReal_compl (show MeasurableSet {ω | X i ω = 1} from (h.meas i) (measurableSet_singleton 1)),h.odd,ite_eq_right hb]
  simp

theorem Bernoulli.piece_le (h : Bernoulli μ X p) (hp : 1/2 ≤ p)
    (i j : ℕ) (w : Bits j) : μ.real {ω | piece X i j ω = w} ≤ p^j := by
  let f : Fin j → ℕ := fun l => i + l.val
  let E (l : Fin j) : Set Ω := {ω | X (f l) ω = w l}
  have inj : Injective f := fun _ _ e => Fin.ext (Nat.add_left_cancel e)
  have eq : {ω | piece X i j ω = w} = ⋂ l, E l := by
    ext x
    simp [E,piece,f,funext_iff]
  have eq' := (h.independent.precomp inj).meas_iInter (s:=E) (by
    intro l
    exact ⟨{w l},measurableSet_singleton _,rfl⟩)
  rw [eq,Measure.real,eq',ENNReal.toReal_prod]
  have u (l : Fin j) : μ.real (E l) ≤ p := by
    unfold E
    rw [h.fiber]
    split <;> linarith
  simpa [Measure.real] using Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun l _ => measureReal_nonneg (μ:=μ) (s:=E l)) (fun l _ => u l)

theorem Bernoulli.ident (h : Bernoulli μ X p) (i : ℕ) :
    IdentDistrib (X i) (X 0) μ μ := by
  refine ⟨(h.meas i).aemeasurable,(h.meas 0).aemeasurable,Measure.ext_of_singleton ?_⟩
  intro b
  rw [Measure.map_apply (h.meas i) (measurableSet_singleton _),
    Measure.map_apply (h.meas 0) (measurableSet_singleton _)]
  have e := (h.fiber i b).trans (h.fiber 0 b).symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp e

theorem Bernoulli.strong (h : Bernoulli μ X p) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ((ones (piece X 0 n ω)):ℝ)/n) atTop (𝓝 p) := by
  let f : Fin 2 → ℝ := fun i => i.val
  let Y : ℕ → Ω → ℝ := fun n => f ∘ X n
  let E : Set Ω := {ω | X 0 ω = 1}
  have me : MeasurableSet E := (h.meas 0) (measurableSet_singleton 1)
  have eq : Y 0 = E.indicator 1 := by
    funext ω
    have e : X 0 ω = 0 ∨ X 0 ω = 1 := by omega
    rcases e with e|e <;> simp [E,Y,f,e,Set.indicator]
  have hint : Integrable (Y 0) μ := by
    rw [eq]
    exact (integrable_const (1:ℝ)).indicator me
  have hi : iIndepFun Y μ :=
    h.independent.comp (fun _ => f) (fun _ => measurable_of_finite _)
  have law := strong_law_ae_real Y hint (fun _ _ hij => hi.indepFun hij)
    (fun i => (h.ident i).comp (measurable_of_finite f))
  have ev : (∫ x, Y 0 x ∂μ) = p := by rw [eq,integral_indicator_one me]; exact h.odd 0
  rw [ev] at law
  filter_upwards [law] with ω hw
  apply hw.congr
  intro n
  simp [ones,piece,Y,f]
  rw [← Fin.sum_univ_eq_sum_range]

theorem Bernoulli.piece_small (h : Bernoulli μ X p) (hp : 1/2 ≤ p)
    (hk : 0 ≤ κ) (k : κ < Real.log 2 / 4) (i L : ℕ) :
    μ.real {ω | SmallWord (piece X i L ω) κ} ≤ 3 * Real.exp (2*κ*L) * p^(L/2) := by
  let E := fun r => {ω | piece X i (L/2) ω = prefixFor κ L r}
  have sub : {ω | SmallWord (piece X i L ω) κ} ⊆ ⋃ r ∈ candidates κ L, E r := by
    intro ω hw
    obtain ⟨r,hr,eq⟩ := small_prefix k _ hw
    exact Set.mem_iUnion₂.mpr ⟨r,hr,funext eq⟩
  have pp : 0 ≤ p := by linarith
  calc
    _ ≤ _ := measureReal_mono sub (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ candidates κ L, p^(L/2) :=
      Finset.sum_le_sum (fun _ _ => h.piece_le hp _ _ _)
    _ = (candidates κ L).card * p^(L/2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (candidates_card hk L) (by positivity)

theorem piece_decay (p0 : 0 < p) (p1 : p < 1) (L : ℕ) :
    3 * Real.exp (2*κ*L) * p^(L/2) ≤
      (3 * Real.exp (-Real.log p)) * Real.exp ((2*κ + Real.log p/2)*L) := by
  have e : p^(L/2) = Real.exp (((L/2:ℕ):ℝ)*Real.log p) := by
    rw [Real.exp_nat_mul,Real.exp_log p0]
  rw [e,mul_assoc 3,mul_assoc 3,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have l : (L:ℝ) ≤ 2*(((L/2:ℕ):ℝ)+1) := by
    exact_mod_cast (show L ≤ 2*(L/2+1) by omega)
  linarith [mul_le_mul_of_nonpos_right l (Real.log_neg p0 p1).le]

def occurrence (X : ℕ → Ω → Fin 2) (κ : ℝ) (c L : ℕ) : Set Ω :=
  ⋃ i ∈ Finset.range (c*L+1), {ω | SmallWord (piece X i L ω) κ}

theorem Bernoulli.occurrence_le (h : Bernoulli μ X p)
    (hp : 1/2 ≤ p) (p1 : p < 1) (hk : 0 ≤ κ) (k : κ < Real.log 2 / 4) (c L : ℕ) :
    μ.real (occurrence X κ c L) ≤
      (c*L+1:ℝ)*((3 * Real.exp (-Real.log p)) * Real.exp ((2*κ + Real.log p/2)*L)) := by
  have p0 : 0 < p := by linarith
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have e := sum_le_sum (s:=Finset.range (c*L+1)) (fun i _ =>
    (h.piece_small hp hk k i L).trans (piece_decay p0 p1 L))
  simpa only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    using e


theorem exp_summable (c : ℕ) {a d : ℝ} (hd : d < 0) :
    Summable (fun L : ℕ => (c*L+1:ℝ) * (a * Real.exp (d*L))) := by
  have h0 := (Real.summable_pow_mul_exp_neg_nat_mul 0 (neg_pos.mpr hd)).mul_left a
  have h1 := (Real.summable_pow_mul_exp_neg_nat_mul 1 (neg_pos.mpr hd)).mul_left (c*a:ℝ)
  apply (h1.add h0).congr
  intro i
  simp only [neg_neg,pow_one,pow_zero]
  ring

theorem Bernoulli.avoid (h : Bernoulli μ X p) (hp : 1/2 ≤ p)
    (p1 : p < 1) (hk : 0 ≤ κ) (k : κ < Real.log 2/4) (kp : κ < -Real.log p/4)
    (c : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, ω ∉ occurrence X κ c L := by
  have t := exp_summable c (a:=3*Real.exp (-Real.log p))
    (d:=2*κ+Real.log p/2) (by linarith)
  have e : Summable (fun L => μ.real (occurrence X κ c L)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun _ => h.occurrence_le hp p1 hk k c _) t
  apply ae_eventually_notMem
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using e.tsum_ofReal_ne_top

def AvoidsLong (X : ℕ → Ω → Fin 2) (κ : ℝ) (ω : Ω) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ i L, i+L ≤ N → η * N ≤ L →
    ¬ SmallWord (piece X i L ω) κ

theorem Bernoulli.clean (h : Bernoulli μ X p) (hp : 1/2 ≤ p) (p1 : p < 1)
    (hk : 0 ≤ κ) (k : κ < Real.log 2/4) (kp : κ < -Real.log p/4) :
    ∀ᵐ ω ∂μ, AvoidsLong X κ ω := by
  filter_upwards [ae_all_iff.mpr (fun c => h.avoid hp p1 hk k kp c)] with ω hw
  intro η pos
  obtain ⟨c,hc⟩ := exists_nat_gt (1/η)
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp (hw c)
  have lim : Tendsto (fun N : ℕ => η * N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop pos
  filter_upwards [lim.eventually (eventually_ge_atTop (L₀:ℝ))] with N hN
  intro i L le lg sm
  have b : L₀ ≤ L := by exact_mod_cast (hN.trans lg)
  have start : i ≤ c*L := by
    have e := (div_lt_iff₀ pos).mp hc
    have g : (i:ℝ) ≤ N := by exact_mod_cast (show i ≤ N by omega)
    have t : (i:ℝ) ≤ (c:ℝ)*L := by
      linarith [mul_le_mul_of_nonneg_right e.le (Nat.cast_nonneg (α:=ℝ) N),
        mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) c)]
    exact_mod_cast t
  exact hL L b (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le start),sm⟩)

theorem Bernoulli.typical (h : Bernoulli μ X p) (hp : 1/gamma < p) (p1 : p < 1) :
    ∃ κ > (0:ℝ), ∀ᵐ ω ∂μ, AvoidsLong X κ ω ∧
      Tendsto (fun n => ((ones (piece X 0 n ω)):ℝ)/n) atTop (𝓝 p) := by
  have g := gamma_range
  have p2 : 1/2 ≤ p := by
    apply le_trans _ hp.le
    rw [le_div_iff₀ (by linarith : 0 < gamma)]
    linarith [g.2]
  have pl := Real.log_neg (by linarith : 0 < p) p1
  obtain ⟨κ,k,l⟩ := exists_between (lt_min (by linarith [log_two_pos] : 0 < Real.log 2/4)
    (by linarith : 0 < -Real.log p/4))
  exact ⟨κ,k,(h.clean p2 p1 k.le (lt_min_iff.mp l).1 (lt_min_iff.mp l).2).and h.strong⟩


end Finite
end Crossings
