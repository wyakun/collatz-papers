module

public import Collatz.Polynomial.Suffix

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

variable {K c e t k : ℕ} {a : R} {f : R[X]} {q β r κ y δ : ℝ}

lemma slack (hb : slope < β) (hq : q < slope)
    (hk : score β q = κ) (hr : score slope q < r) :
    ∃ y δ : ℝ, 0 < y ∧ y < 1 ∧ 0 < δ ∧ q+δ < slope ∧
      slope < β*y+(1-y)*(q-δ) ∧ y*κ+(1-y)*score (q+δ) q < r := by
  let x := share β q
  have hp := (share_range hb.le hq).1
  have hpos : 0 < β-q := sub_pos.mpr (hq.trans hb)
  have hx : x < 1 := (div_lt_one hpos).mpr (by linarith)
  have hxe : β*x+(1-x)*q = slope := by
    have he : x*(β-q) = slope-q := div_mul_cancel₀ _ hpos.ne'
    linarith
  have hc : x*κ+(1-x)*score q q = score slope q := by
    rw [← hk,← hxe,score,score,score]
    ring
  let C := fun y : ℝ => y*κ+(1-y)*score q q
  have hy₀ : ∀ᶠ y in 𝓝 x, C y < r :=
    (show ContinuousAt C x by unfold C; fun_prop).eventually_lt continuousAt_const
      (hc.trans_lt hr)
  obtain ⟨y,hxy,hy,hyr⟩ := ((frequently_gt_nhds x).and_eventually
    ((eventually_lt_nhds hx).and hy₀)).exists
  have hs : slope < β*y+(1-y)*q := by nlinarith
  have hd₁ : ∀ᶠ δ in 𝓝 (0:ℝ), q+δ < slope :=
    (show ContinuousAt (fun δ => q+δ) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa)
  have hd₂ : ∀ᶠ δ in 𝓝 (0:ℝ), slope < β*y+(1-y)*(q-δ) :=
    continuousAt_const.eventually_lt
      (show ContinuousAt (fun δ => β*y+(1-y)*(q-δ)) 0 by fun_prop) (by simpa)
  have hd₃ : ∀ᶠ δ in 𝓝 (0:ℝ), y*κ+(1-y)*score (q+δ) q < r :=
    (show ContinuousAt (fun δ => y*κ+(1-y)*score (q+δ) q) 0 by unfold score; fun_prop).eventually_lt
      continuousAt_const (by simpa using hyr)
  obtain ⟨δ,hd,h₁,h₂,h₃⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    (hd₁.and (hd₂.and hd₃))).exists
  exact ⟨y,δ,hp.trans hxy,hy,hd,h₁,h₂,h₃⟩

lemma Trend.sub_nat {n : ℕ → ℕ} (hn : Trend (fun t => (n t:ℝ)) y) (hy : y < 1) :
    Trend (fun t => ((t-n t:ℕ):ℝ)) (1-y) := by
  apply (trend_id.sub hn).congr
  filter_upwards [hn.eventually_lt trend_id hy] with t ht
  rw [Nat.cast_sub (Nat.cast_le.mp ht.le)]

theorem tilted_lower {n w b : ℕ → ℕ} {Y : ℕ → ℝ} {z : ℝ}
    (hq : Tilt q) (hδ : 0 < δ) (hm : q+δ < slope)
    (hn : Trend (fun t => (n t:ℝ)) y) (hy : y < 1)
    (hw : Trend (fun t => (w t:ℝ)) (β*y))
    (hb : Trend (fun t => (b t:ℝ)) z) (hj : slope < β*y+(1-y)*(q-δ))
    (hr : z*log 2 + (1-y)*score (q+δ) q < r)
    (hl : ∀ᶠ t in atTop, chance safe (n t) (w t) t / 2^b t ≤ Y t) : Heavy r Y := by
  have hL := hn.sub_nat hy
  have htop := hL.nat_pos (by linarith)
  have hp : 0 < (slope-q-δ)/2 := by linarith
  have hcnt := (trend_id.mul slope).eventually_lt (hw.add (hL.mul (q-δ))) (by simpa)
  have hcost := ((hL.mul (-score (q+δ) q)).add_const (log ((slope-q-δ)/2))).sub
    (hb.mul (log 2))
  apply Heavy.exp_lower hcost (by linarith)
  filter_upwards [hl,hcnt,htop.eventually (viable_lower hq hδ hm),
    hn.eventually_lt trend_id hy] with t h0 h1 h2 h3
  have h4 := h2 (n t) (w t) t (Nat.cast_le.mp h3.le) rfl h1
  refine le_trans ?_ ((div_le_div_of_nonneg_right h4 (by positivity : (0:ℝ) ≤ 2^b t)).trans h0)
  rw [exp_sub,exp_cost,exp_add,exp_log hp,mul_neg,neg_mul]

theorem Charts.advantage (hc : Charts f a K c e) (hf : 0 < f.natDegree)
    (ha : Admissible (f.eval a)) (h : Frequency (f.eval a) β)
    (hb : slope < β) (hq : Tilt q) (hq' : q < slope)
    (hk : score β q = kappa f a) (hr : score slope q < r) :
    Heavy r (massAt f safe 0 0) := by
  obtain ⟨y,δ,hy,hy',hδ,hm,hj,hr'⟩ := slack hb hq' hk hr
  let m := mult f a
  let z := y/m
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (mult_pos hf a)
  have hz : 0 < z := div_pos hy hp
  have he : (mult f a:ℝ) * z = y := mul_div_cancel₀ _ hp.ne'
  let k (t : ℕ) := ⌊z * t⌋₊
  let n (t : ℕ) := indexDepth f a c e (k t)
  let w (t : ℕ) := weight (f.eval (branch a (k t) 0)) (n t)
  have ht : Trend (fun t => (k t:ℝ)) z := trend_floor hz.le
  have hn : Trend (fun t => (n t:ℝ)) y := by
    have H := (depth_trend f a c e).comp (u := k) ht hz
    rwa [he] at H
  have hw : Trend (fun t => (w t:ℝ)) (β*y) := by
    have H := (hc.count_trend hf h 0).comp (u := k) ht hz
    rwa [mul_assoc,he] at H
  have hu : Trend (fun t => ((k t+1+e:ℕ):ℝ)) z := by
    simpa only [Nat.cast_add,Nat.cast_one] using (ht.add_const 1).add_const e
  apply tilted_lower hq hδ hm hn hy' hw hu hj
  · have hcost : z*log 2 = y*kappa f a := by
      rw [kappa,← he,mul_assoc, mul_left_comm (mult f a:ℝ),mul_div_cancel₀ _ hp.ne']
    rwa [hcost]
  have hg := ht.nat_pos hz
  filter_upwards [hg.eventually (eventually_ge_atTop K),
    hg.eventually (hc.viable hf ha h hb),hn.eventually_lt trend_id hy'] with t hK hv hnt
  refine le_trans ?_ (massAt_root f safe (k t+1+e) (branch a (k t) 0) t)
  have hh := (hc.chart (k t) hK 0).mass_eq (depth_pos _ _ _ _ _) safe (Nat.cast_le.mp hnt.le)
  rw [hh,ite_eq_left]
  · exact le_rfl
  exact fun _ => hv 0

lemma dyadic_lower (hf : 0 < f.natDegree) (a : R) (t : ℕ) :
    exp (-(t:ℝ)*kappa f a - log 2) ≤ (1:ℝ)/2^(t/mult f a + 1) := by
  rw [cost_eq,exp_le_exp,Nat.cast_add,Nat.cast_one]
  have h : ((t/mult f a:ℕ):ℝ) * log 2 ≤ (t:ℝ) * kappa f a := by
    have hl := mul_le_mul_of_nonneg_right
      (show (mult f a:ℝ)*((t/mult f a:ℕ):ℝ) ≤ t by exact_mod_cast Nat.mul_div_le t (mult f a))
      (kappa_pos hf a).le
    rwa [mul_comm (mult f a:ℝ),mul_assoc,kappa_mul hf] at hl
  linarith

theorem critical_lower (hf : 0 < f.natDegree) (ha : Admissible (f.eval a)) :
    ∀ᶠ t : ℕ in atTop, exp (-(t:ℝ)*kappa f a - log 2) ≤ massAt f safe 0 0 t := by
  obtain ⟨K,c,e,hc⟩ := charts hf a
  have hm := mult_pos hf a
  filter_upwards [(Nat.tendsto_div_const_atTop hm.ne').eventually (eventually_ge_atTop K)]
    with t hk
  apply (dyadic_lower hf a t).trans
  refine le_trans ?_ (massAt_root f safe (t/mult f a + 1) a t)
  rw [hc.deep (by omega) (Nat.lt_mul_div_succ t hm).le,obs,ite_eq_left]
  exact ha t

theorem heavy_survival (hf : 0 < f.natDegree) (ha : (regularSet f).Nonempty)
    {b : R → ℝ} (h : Frequencies f b) (hr : opt f b < r) :
    Heavy r (massAt f safe 0 0) := by
  rcases (optimum hf b).1 with he | ⟨a,hact,he⟩
  · exact regular_heavy (he.symm.trans_lt hr) ha
  have hb := (h a hact).lower hact.2
  have hv : sInf (values (b a) (kappa f a)) < r := he.trans_lt hr
  by_cases ht : threshold (b a) ≤ kappa f a
  · rw [(regular_minimum hb ht).csInf_eq] at hv
    exact regular_heavy hv ha
  obtain ⟨q,⟨hq,hk⟩,-⟩ := choose_bias hb (kappa_pos hf _) (lt_of_not_ge ht)
  rw [(improved_minimum hb hq hk).1.csInf_eq] at hv
  rcases hb.eq_or_lt with H|H
  · rw [← H] at hk
    rw [hk] at hv
    have ht' : Trend (fun t : ℕ => -(t:ℝ)*kappa f a - log 2) (-(kappa f a)) := by
      simpa only [mul_neg,neg_mul,one_mul,sub_eq_add_neg] using
        (trend_id.mul (-kappa f a)).add_const (-log 2)
    exact Heavy.exp_lower ht' (by linarith) (critical_lower hf hact.2)
  obtain ⟨K,c,e,hc⟩ := charts hf a
  exact hc.advantage hf hact.2 (h a hact) H ⟨hq.1,hq.2.trans slope_bias.2⟩ hq.2 hk hv

theorem poly_rate {p : ℤ[X]} (hp : Starts p) (hr : (regularSet (lift2 p)).Nonempty)
    {b : R → ℝ} (h : Frequencies (lift2 p) b) :
    Tendsto (fun t : ℕ => -log (actual p safe t) / t) atTop (𝓝 (opt (lift2 p) b)) := by
  have hl := log_limit (light_survival hp.nonconstant h (r := ·) ·)
    (heavy_survival hp.nonconstant hr h (r := ·) ·)
  apply hl.congr'
  filter_upwards [hp.transfer] with t ht
  rw [ht safe]

end

end Collatz.Local
