module

public import Collatz.Polynomial.Trend
public import Collatz.CriticalRate.Upper

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

variable {x a : R} {β r : ℝ} {f : R[X]} {K c e k : ℕ}

def Frequency (x : R) (β : ℝ) := Trend (fun t => (weight x t:ℝ)) β

def Frequencies (f : R[X]) (β : R → ℝ) :=
  ∀ a ∈ active f, Frequency (f.eval a) (β a)

def kappa (f : R[X]) (a : R) := log 2 / mult f a

def value (f : R[X]) (β : R → ℝ) (a : R) :=
  sInf (values (β a) (kappa f a))

def criticalCosts (f : R[X]) (β : R → ℝ) : Set ℝ :=
  insert (rate 2) (value f β '' active f)

def opt (f : R[X]) (β : R → ℝ) := sInf (criticalCosts f β)

lemma kappa_pos (hf : 0 < f.natDegree) (a : R) : 0 < kappa f a :=
  div_pos (log_pos (by norm_num)) (Nat.cast_pos.mpr (mult_pos hf a))

lemma kappa_mul (hf : 0 < f.natDegree) (a : R) :
    (mult f a:ℝ) * kappa f a = log 2 :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr (mult_pos hf a)).ne'

lemma Frequency.lower (h : Frequency x β) (ha : Admissible x) : slope ≤ β := by
  apply ge_of_tendsto h
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (admissible_iff.mp ha t ht).le

lemma Frequency.upper (h : Frequency x β) : β ≤ 1 := by
  apply le_of_tendsto h
  filter_upwards with t
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (weight_le _ _)) (by positivity)

lemma depth_trend (f : R[X]) (a : R) (c e : ℕ) :
    Trend (fun k => (indexDepth f a c e k:ℝ)) (mult f a) := trend_affine _ _

lemma Frequency.weight_trend (h : Frequency (f.eval a) β) (hf : 0 < f.natDegree) :
    Trend (fun k => (weight (f.eval a) (mult f a * k):ℝ)) (β*mult f a) :=
  Trend.comp (x := fun t => (weight (f.eval a) t:ℝ)) (u := fun k => mult f a*k) h (trend_mul_nat (mult f a)) (Nat.cast_pos.mpr (mult_pos hf a))

lemma Charts.count_trend (hc : Charts f a K c e) (hf : 0 < f.natDegree)
    (h : Frequency (f.eval a) β) (i : ℕ) :
    Trend (fun k => (weight (f.eval (branch a k i)) (indexDepth f a c e k):ℝ))
      (β*mult f a) := by
  have hw := h.weight_trend hf
  apply hw.squeeze (hw.add_const (↑(c+2*e+1 : ℕ)))
  filter_upwards [eventually_ge_atTop K] with k hk
  have he := hc.counts hk i
  exact ⟨Nat.cast_le.mpr he.1,by rw [← Nat.cast_add]; exact Nat.cast_le.mpr he.2⟩

lemma Charts.viable (hc : Charts f a K c e) (hf : 0 < f.natDegree)
    (ha : Admissible (f.eval a)) (h : Frequency (f.eval a) β) (hb : slope < β) :
    ∀ᶠ k in atTop, ∀ i, Good (f.eval (branch a k i)) (indexDepth f a c e k) := by
  have hpos : (0:ℝ) < mult f a := Nat.cast_pos.mpr (mult_pos hf a)
  have hh := ((depth_trend f a c e).mul slope).eventually_lt (h.weight_trend hf)
    (by nlinarith)
  filter_upwards [hh,eventually_ge_atTop K] with k hk hK i
  have hag := hc.centers hK i
  have hg := (ha (mult f a*k)).transfer (hag.mono (Nat.le_add_right _ _))
  apply good_iff.mpr
  intro j hj hj'
  by_cases hm : j ≤ mult f a*k
  · exact good_iff.mp hg _ hj hm
  have hw := (weight_bounds (hag.mono (Nat.le_add_right _ _))
    (le_of_not_ge hm)).1
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') slope_bias.1.le).trans_lt
    (hk.trans_le (Nat.cast_le.mpr hw))

lemma Charts.exists_regular (hc : Charts f a K c e) (hf : 0 < f.natDegree)
    (ha : Admissible (f.eval a)) (h : Frequency (f.eval a) β) (hb : slope < β) :
    (regularSet f).Nonempty := by
  obtain ⟨k,hk,hg⟩ := ((eventually_ge_atTop K).and (hc.viable hf ha h hb)).exists
  obtain ⟨y,hy,hv⟩ := (hc.chart k hk 0).extend (hg 0)
  exact ⟨y,hc.regular k hk 0 y hy,hv⟩

theorem finite_least {S : Set ℝ} (hf : S.Finite) (hn : S.Nonempty) :
    IsLeast S (sInf S) := by
  obtain ⟨x,hx,hm⟩ := hf.exists_minimal hn
  have h : IsLeast S x := ⟨hx,fun y hy => (le_total x y).elim id (fun e => hm hy e)⟩
  exact h.csInf_eq.symm ▸ h

theorem optimum (hf : 0 < f.natDegree) (b : R → ℝ) :
    IsLeast (criticalCosts f b) (opt f b) :=
  finite_least (((active_finite hf).image (value f b)).insert _) ⟨_,Set.mem_insert _ _⟩

lemma opt_le_regular (hf : 0 < f.natDegree) (b : R → ℝ) : opt f b ≤ rate 2 :=
  (optimum hf b).2 (Set.mem_insert _ _)

lemma opt_le_value (hf : 0 < f.natDegree) (b : R → ℝ) (ha : a ∈ active f) :
    opt f b ≤ value f b a :=
  (optimum hf b).2 (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ ha))

theorem strict_improvement (hf : 0 < f.natDegree) {b : R → ℝ} (h : Frequencies f b) :
    opt f b < rate 2 ↔ ∃ a ∈ active f, kappa f a < threshold (b a) := by
  constructor
  · intro hl
    rcases (optimum hf b).1 with he | ⟨a,ha,he⟩
    · exact False.elim (hl.ne he)
    refine ⟨a,ha,(improvement_iff ((h a ha).lower ha.2) (kappa_pos hf a)).mp ?_⟩
    exact (show value f b a < rate 2 from he.trans_lt hl)
  rintro ⟨a,ha,hl⟩
  exact (opt_le_value hf b ha).trans_lt
    ((improvement_iff ((h a ha).lower ha.2) (kappa_pos hf a)).mpr hl)

lemma bias_rate (hb : slope ≤ β) (hk : 0 < r) :
    ∃ q, Tilt q ∧ q ≤ slope ∧ score β q ≤ r ∧ IsLeast (values β r) (score slope q) := by
  rcases lt_or_ge r (threshold β) with h|h
  · obtain ⟨q,⟨hq,he⟩,-⟩ := choose_bias hb hk h
    exact ⟨q,⟨hq.1,hq.2.trans slope_bias.2⟩,hq.2.le,he.le,(improved_minimum hb hq he).1⟩
  refine ⟨slope,tilt_slope,le_rfl,by rwa [← threshold_eq],?_⟩
  rw [← J_score tilt_slope,J_square]
  exact regular_minimum hb h

lemma minimum_le_cost (hb : slope ≤ β) (hk : 0 < r) :
    sInf (values β r) ≤ r := by
  obtain ⟨q,-,-,-,hq⟩ := bias_rate hb hk
  rw [hq.csInf_eq]
  exact hq.2 ⟨1,⟨zero_le_one,le_rfl⟩,at_one β r⟩

lemma threshold_lower (hb : slope ≤ β) : rate 2 ≤ threshold β := by
  rw [threshold_eq,← J_square,J_score tilt_slope,CriticalRate.shift slope_bias β slope]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hb)
    (odds_nonneg slope_bias tilt_slope.1.le))

end

end Collatz.Local
