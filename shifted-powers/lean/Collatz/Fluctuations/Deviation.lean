module

public import Collatz.Fluctuations.Index

/-!
# The suffix and its zero count on the central scale
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

variable {q x : ℝ} {m z : ℕ → ℕ}

def remainderLength (m : ℕ → ℕ) (b t : ℕ) := t - m t - b

lemma Central.fits (hp : Central q x m) (hq : Bias q) (b : ℕ) :
    ∀ᶠ t in atTop, remainderLength m b t + m t + b = t := by
  filter_upwards [hp.kept hq,remains b] with t h h'
  unfold remainderLength
  omega

theorem Central.length (hp : Central q x m) (hq : Bias q) (b : ℕ) :
    Tendsto (fun t => (remainderLength m b t:ℝ)/t) atTop (𝓝 (1-center q)) := by
  have ht := ((hp.proportion hq).const_sub 1).sub
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (b:ℝ))
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hp.fits hq b,eventually_gt_atTop 0] with t h h'
  have h₁ : (remainderLength m b t:ℝ)+m t+b=t := by exact_mod_cast h
  field_simp
  linarith

lemma Central.grows (hp : Central q x m) (hq : Bias q) (b : ℕ) :
    Tendsto (remainderLength m b) atTop atTop :=
  index_limit (rest_pos hq) tendsto_id (hp.length hq b)

theorem Central.feasible (hp : Central q x m) (hq : Bias q)
    (hz : Target z) (b : ℕ) :
    ∀ᶠ t in atTop, z t ≤ remainderLength m b t := by
  have hh : 1-slope < 1-center q := by linarith [center_lt hq]
  have h' := (hp.length hq b).sub (Fluctuations.proportion hz)
  filter_upwards [h'.eventually (Ioi_mem_nhds (sub_pos.mpr hh)),
    eventually_gt_atTop 0] with t ht h
  have hv := (div_lt_div_iff_of_pos_right (by positivity : 0 < (t:ℝ))).mp (sub_pos.mp ht)
  exact_mod_cast hv.le

theorem Central.root_gap (hp : Central q x m) (hq : Bias q)
    (hz : Target z) (b : ℕ) :
    Tendsto (fun t => ((z t:ℝ)-remainderLength m b t*(1-q))/√t) atTop
      (𝓝 (spread q*x*(1-q))) := by
  unfold Target at hz
  have ht := hz.add (((hp.root hq).add (sqrt_grows.const_div_atTop (b:ℝ))).mul_const (1-q))
  rw [add_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [hp.fits hq b] with t h
  have hh : (remainderLength m b t:ℝ)=t-(m t:ℝ)-b := by
    have h₁ : (remainderLength m b t:ℝ)+m t+b=t := by exact_mod_cast h
    linarith
  rw [hh,← center_eq hq]
  ring

theorem Central.displacement (hp : Central q x m) (hq : Bias q)
    (hz : Target z) (b : ℕ) :
    Tendsto (fun t => distance (1-q) (remainderLength m b t) (z t)) atTop
      (𝓝 (√(varBit q)*x)) := by
  have hn := Real.sqrt_pos.mpr (rest_pos hq)
  have ht := (hp.root_gap hq hz b).div (hp.length hq b).sqrt hn.ne'
  have h₀ : spread q*x*(1-q)/√(1-center q) = √(varBit q)*x := by
    have := hq.compl.1
    rw [spread]
    field_simp
  rw [h₀] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Pi.div_apply,distance,Real.sqrt_div (by positivity)]
  exact div_div_div_cancel_right₀ (by positivity : √(t:ℝ) ≠ 0) _ _

end

end Collatz.Fluctuations
