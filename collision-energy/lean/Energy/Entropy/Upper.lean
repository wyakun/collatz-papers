module

public import Energy.Entropy.Lower
public import Energy.Entropy.Critical

@[expose] public section

/-! An upper bound at the geometric entropy threshold. -/

namespace Energy.Entropy
open Real Finset Filter Topology
noncomputable section

lemma rate_witness {t b : ℝ} (h : Critical t) (hb : b < divergence t) :
    ∃ s : ℝ, 1/2 < s ∧ s < 1 ∧ (exp b)^s * Overlap.rate s < 1 := by
  obtain ⟨s,hs,hs',hr⟩ := balanced h
  have hp : 0 < s := by linarith
  have hq := Overlap.rate_pos hp
  refine ⟨s,hs,hs',?_⟩
  rw [← log_lt_log_iff (by positivity) (by norm_num),log_one,
    log_mul (by positivity) hq.ne',log_rpow (exp_pos _),log_exp,hr]
  nlinarith

theorem upper (hm : Mixing) (hp : PairMoment) {t b : ℝ} (h : Critical t)
    (hb : 0 < b) (hd : b < divergence t) :
    (∃ B : ℝ, ∀ᶠ H : ℝ in atTop, overlapLimit H ≤ slope*(log H/b) + B) ∧
    (∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      (m:ℝ) - (d+m:ℕ)*totalVariation m d ≤ log m / b + B) := by
  obtain ⟨s,hs,hs',hr⟩ := rate_witness h hd
  have hL : 4/3 < (2:ℝ) := by norm_num
  have hR := one_lt_exp_iff.mpr hb
  constructor
  · obtain ⟨B,_,hB⟩ := Overlap.overlap_rates hm hp hL hR hs.le hs'.le hr
    refine ⟨B,?_⟩
    filter_upwards [hB] with H hH
    simpa only [log_exp] using hH.2
  obtain ⟨B,_,hB⟩ := Overlap.deficit_rates hm hp hL hR hs.le hs'.le hr
  refine ⟨B,?_⟩
  filter_upwards [hB] with m hm'
  intro d
  simpa only [log_exp] using (hm' d).2

end
end Energy.Entropy
