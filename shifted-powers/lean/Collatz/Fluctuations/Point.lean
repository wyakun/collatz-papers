module

public import Collatz.Fluctuations.Deviation

/-!
# Pointwise normal limit for the mass of a length
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

lemma zero_mass (q : ℝ) {n z : ℕ} (hz : z ≤ n) :
    hit q z n = Rates.atom (1-q) n z := by
  have he : hit q z n = Rates.atom q n (n-z) := by
    apply prob_congr
    intro w
    have := count_le w
    unfold zc
    omega
  rw [he,atom_choose,atom_choose,Nat.choose_symm hz,
    Nat.sub_sub_self hz,sub_sub_cancel]
  ring

variable {q x : ℝ} {m z : ℕ → ℕ}

theorem Central.ratio (hp : Central q x m) (hq : Bias q) (b : ℕ) :
    Tendsto (fun t => rt (remainderLength m b t)/√t) atTop
      (𝓝 (√(1-center q))) := by
  have ht := ((hp.length hq b).add (tendsto_natCast_atTop_atTop (R := ℝ)
    |>.const_div_atTop 1)).sqrt
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  change √((remainderLength m b t:ℝ)/t+1/t) = rt (remainderLength m b t)/√t
  rw [← add_div,rt,Real.sqrt_div (by positivity)]

lemma normalize (hq : Bias q) (x : ℝ) :
    (1-q)*spread q/√(1-center q) *
    (density (1-q)*exp (-(√(varBit q)*x)^2/(2*varBit (1-q)))) = phi x := by
  have hv := varBit_pos hq
  have hh := hq.compl.1
  have hu := Real.sqrt_pos.mpr (rest_pos hq)
  have hc : varBit (1-q) = varBit q := by simp [varBit,mul_comm]
  rw [mul_pow,sq_sqrt hv.le,hc,show -(varBit q*x^2)/(2*varBit q) = -x^2/2 by
    field_simp]
  rw [density,hc,sqrt_mul (by positivity),spread,phi]
  field_simp

theorem local_hit (hq : Bias q) (hp : Central q x m)
    (hz : Target z) (b : ℕ) :
    Tendsto (fun t : ℕ => (1-q)*(spread q*√t)*hit q (z t) (remainderLength m b t))
      atTop (𝓝 (phi x)) := by
  have hg := hp.grows hq b
  have hf := hp.feasible hq hz b
  have he : ∀ᶠ t in atTop, z t + (remainderLength m b t - z t) = remainderLength m b t :=
    hf.mono fun _ h => Nat.add_sub_of_le h
  have ha := atom_gaussian (l := fun t => remainderLength m b t-z t) hq.compl
    hg he (hp.displacement hq hz b)
  have ht := ((tendsto_const_nhds (x := (1-q)*spread q)).div
    (hp.ratio hq b) (Real.sqrt_pos.mpr (rest_pos hq)).ne').mul ha
  rw [normalize hq] at ht
  apply ht.congr'
  filter_upwards [hf,eventually_gt_atTop 0] with t h h'
  rw [Pi.div_apply,zero_mass q h]
  have hh := rt_pos (remainderLength m b t)
  field_simp

end

end Collatz.Fluctuations
