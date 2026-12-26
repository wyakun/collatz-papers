module

public import Records.Peel
public import Collatz.Matching.Observed
public import Collatz.Fourier.Ordered

/-! Section 5. Indicator weights on the actual Bernoulli word. The
matching depends on the count, with no restriction on the observation
used later to define a comparison event. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Exchange Exchange.FreeWord Matching Matching.Fibres
open Conditioning Fourier Fourier.Ordered Filter Finset Classical
open GapLaw (radius radius_pos loss)

noncomputable section

structure Sides where
  inside : Cut → ℝ → Prop
  inner : ∀ i z, 0 < z → z < i.width → inside i z
  outer : ∀ i z, inside i z → z ≤ i.width

def closed : Sides := ⟨fun i z => z ≤ i.width, fun _ _ _ h => h.le,fun _ _ h => h⟩

def Sides.test (s : Sides) (i : Cut) (n C : ℕ) :=
  s.inside i (Sample.rotate (Interior.angle (n+i.h) i.b C) i.shift)

abbrev Observation := (ℕ → ℕ) × (ℕ → ℕ)
abbrev MatchingAt := ℕ → ℕ → Finset ℕ

def tag (J : MatchingAt) {d : ℕ} (y : Bits d) := observed (J d (count y)) (pad y)

/-- A matching for each count and length. Bounds are for each central
count. We will choose the matchings using Corollary 6.10 of Fourier--Rees. -/
def FibreAt (J : MatchingAt) (B v δ : ℝ) (d : ℕ) :=
  ∀ s, s ≤ d → central d s → DisjointPairs (d+1) (J d s) ∧
    ∀ h p : ℕ, (h:ℝ) ≤ B*d → (p:ℝ) ≤ B*d →
    ∃ u : ℝ, ∃ e : Cell (s+1) (d+1) (observed (J d s)) → ℝ,
      (∀ t, 0 ≤ e t) ∧ (∑ t, mass _ t * e t) ≤ δ ∧
      ∀ t, Controls (law _ t) d s h p u v (e t)

theorem choose_fibres (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) {B A : ℝ} (hb : 0 < B) (ha : 0 < A) :
    ∃ J : MatchingAt, ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      FibreAt J B v (C * loss A d) d := by
  obtain ⟨u,v,C,_,hv,hC,H⟩ := conditional_free lines logs
    (show (0:ℝ) < 1/4 by norm_num) hb ha
  obtain ⟨D,hD⟩ := eventually_atTop.mp H
  have hx (d s : ℕ) : ∃ I : Finset ℕ, D ≤ d → s ≤ d → central d s →
      DisjointPairs (d+1) I ∧ ∀ h p : ℕ, (h:ℝ) ≤ B*d → (p:ℝ) ≤ B*d →
      ∃ e : Cell (s+1) (d+1) (observed I) → ℝ, (∀ t, 0 ≤ e t) ∧
        (∑ t, mass _ t * e t) ≤ C * loss A d ∧
        ∀ t, Controls (law _ t) d s h p u v (e t) := by
    by_cases he : D ≤ d ∧ central d s
    · obtain ⟨I,hi,ht⟩ := hD d he.1 s he.2.1 he.2.2
      exact ⟨I,fun _ _ _ => ⟨hi,fun h p hh hp =>
        ht h p hh hp Observation (observed I) (observed_stable hi)⟩⟩
    exact ⟨∅,fun hd _ hs => (he ⟨hd,hs⟩).elim⟩
  choose J hJ using hx
  refine ⟨J,v,C,hv,hC,?_⟩
  filter_upwards [eventually_ge_atTop D] with d hd
  intro s hs hc
  obtain ⟨hi,ht⟩ := hJ d s hd hs hc
  exact ⟨hi,fun h p hh hp => ⟨u,ht h p hh hp⟩⟩

variable {d s p m : ℕ} {J : MatchingAt} {B v δ : ℝ}

lemma selected_mean {g : Word → Observation} (hs : s ≤ d)
    (P : Observation → Prop) (T : Word → Prop) {w : ℝ} (hw : 0 ≤ w)
    (e : Cell (s+1) (d+1) g → ℝ) (he : ∀ t, 0 ≤ e t)
    (hm : (∑ t, mass g t * e t) ≤ δ)
    (ht : ∀ t, |(law g t).prob T - w| ≤ w*e t) :
    let μ := sample (Nat.succ_pos s) (Nat.succ_le_succ hs)
    |μ.prob (fun W => P (g W) ∧ T W) - w*μ.prob (fun W => P (g W))| ≤ w*δ := by
  dsimp only
  unfold Sample.prob
  rw [← average (Nat.succ_pos s) (Nat.succ_le_succ hs) g,
    ← average (Nat.succ_pos s) (Nat.succ_le_succ hs) g,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hw)
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  have hh (W : Word) (hW : W ∈ (law g t).labels) : g W = t.val := (mem_filter.mp hW).2
  rw [mul_left_comm w,← mul_sub,abs_mul,abs_of_nonneg (mass_nonneg g t),
    mul_left_comm w]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg g t)
  have h₁ : (law g t).prob (fun W => P (g W) ∧ T W) =
      (if P t.val then (law g t).prob T else 0) := by
    unfold Sample.prob
    by_cases h : P t.val
    · rw [ite_eq_left h]
      apply sum_congr rfl
      intro W hW
      simp [hh W hW,h]
    rw [ite_eq_right h]
    conv_rhs => rw [← (law g t).mean_const 0]
    apply sum_congr rfl
    intro W hW
    simp [hh W hW,h]
  have h₂ : (law g t).mean (fun W => if P (g W) then 1 else 0) =
      (if P t.val then 1 else 0) := by
    conv_rhs => rw [← (law g t).mean_const (if P t.val then 1 else 0)]
    apply sum_congr rfl
    intro W hW
    simp only [hh W hW]
  change |(law g t).prob (fun W => P (g W) ∧ T W) - w * (law g t).prob (fun W => P (g W))| ≤ _
  rw [h₁]
  simp only [Sample.prob,h₂]
  by_cases h : P t.val
  · simpa [h,Sample.prob] using ht t
  simp [h,mul_nonneg hw (he t)]

def frozen {d : ℕ} (J : MatchingAt) (P : Bits d → Prop) :=
  ∀ x y, count x = count y → tag J x = tag J y → P x → P y

/-- Conditional interval estimate written as an unnormalised Bernoulli
mass. The first letter of the actual bit block remains free. -/
theorem slice_law (hf : FibreAt J B v δ d) (hs : s ≤ d) (hc : central d s)
    (h p : ℕ) (hh : (h:ℝ) ≤ B*d) (hp : (p:ℝ) ≤ B*d)
    (o : Sides) (i : Cut) (hl : 1/radius v d ≤ i.width) (hu : i.width ≤ 1)
    (z : ℝ) (P : Bits d → Prop) (hsP : frozen J P) :
    let T (W : Word) := o.inside i (Sample.rotate ((localWord d W).X s h p) z)
    |prob slope (fun y : Bits d => count y=s ∧ P y ∧ T (pad y)) -
      i.width*prob slope (fun y : Bits d => count y=s ∧ P y)| ≤
      atom slope d s * (i.width*δ) := by
  intro T
  let g := observed (J d s)
  let Q (t : Observation) := ∃ y : Bits d, count y = s ∧ g (pad y) = t ∧ P y
  have hQ (y : Bits d) (hy : count y = s) : P y ↔ Q (g (pad y)) := by
    refine ⟨fun h => ⟨y,hy,rfl,h⟩,?_⟩
    rintro ⟨x,hx,he,hP⟩
    exact hsP x y (hx.trans hy.symm) (by rw [tag,tag,hx,hy]; exact he) hP
  obtain ⟨u,e,he,hm,ht⟩ := (hf s hs hc).2 h p hh hp
  have hw := (one_div_pos.mpr (radius_pos v d)).le.trans hl
  have hc' : ∀ t, |(law g t).prob T-i.width| ≤ i.width*e t := by
    intro t
    have hx := ht t (fun W => (localWord d W).X s h p) (by
      intro W _
      rw [sub_self,abs_zero]
      positivity)
    apply hx.2 0 i.width z le_rfl hl (by simpa using hu)
    · intro W _ ha hb
      exact o.inner i _ ha (by simpa using hb)
    intro W _ hW
    exact ⟨(Sample.rotate_bounds _ _).1,by simpa using o.outer i _ hW⟩
  have hm' := selected_mean hs Q T hw e he hm hc'
  let μ := sample (Nat.succ_pos s) (Nat.succ_le_succ hs)
  have rewrite_prob (R : Bits d → Prop) (U : Word → Prop)
      (hr : ∀ y, count y=s → (R y ↔ U (pad y))) :
      prob slope (fun y => count y=s ∧ R y) = atom slope d s * μ.prob U := by
    rw [Sample.prob,← pad_average hs (fun W => if U W then 1 else 0),
      conditional slope hs,prob]
    apply E_congr
    intro y
    by_cases hy : count y = s
    · simp [hy,hr y hy]
    simp [hy]
  rw [rewrite_prob (fun y => P y ∧ T (pad y)) (fun W => Q (g W) ∧ T W)
       (fun y hy => and_congr (hQ y hy) Iff.rfl),
    rewrite_prob P (fun W => Q (g W)) hQ,mul_left_comm i.width,
    ← mul_sub,abs_mul,abs_of_nonneg (atom_nonneg slope_bias _ _)]
  exact mul_le_mul_of_nonneg_left hm' (atom_nonneg slope_bias _ _)

end
end Collatz.B2
