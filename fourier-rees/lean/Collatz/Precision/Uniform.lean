module

public import Collatz.Precision.Scales

/-!
# Uniform choice of the band and both smoothing errors
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

/-- The actual error for the canonical test at fixed excess n. -/
def FourierError {s : ℕ} (hs : 0 < s) (n h p F : ℕ) :=
  (GapLaw.uniform s hs n).error (signal (schedule (s+n)) s h p) F

/-- All moduli and all totals in the retained range share one
smoothing scale, including when the geometric mean diverges. -/
structure Ready (ε u v A C : ℝ) (s F : ℕ) (R : ℝ) : Prop where
  margin : Margin ε u
  smooth : 1 ≤ R
  cubeFits : R^3 ≤ (F:ℝ)
  decay : C * loss A s ≤ 1
  grid : radius v s / R ≤ loss A s
  shift : radius v s / N s ≤ loss A s
  discard : radius v s * cutBase ε u ^ s ≤ loss A s
  band : ∀ (hs : 0 < s) (n : ℕ), u*s ≤ n →
    ∀ h p, Fits v s h p → FourierError hs n h p F ≤ C * loss A s

variable {u v w A C ε R : ℝ} {s n h p F : ℕ}

theorem available (he : 0 < ε) (ha : 0 < A) (hx : Exchange) :
    ∃ u v C : ℝ, 0 < v ∧ 0 < C ∧ ∀ᶠ s : ℕ in atTop,
      ∃ F R, Ready ε u v A C s F R := by
  obtain ⟨u,hu⟩ := margin_exists he
  obtain ⟨w,C,hw,hC,ht⟩ := hx u A _ hu.pos ha (rate_pos δ_pos δ_lt)
  obtain ⟨v,hv,hl,hvu,hvw⟩ := shrink hu.pos hw
  have ht' := (loss_zero ha).const_mul C
  rw [mul_zero] at ht'
  refine ⟨u,v,C,hv,hC,?_⟩
  filter_upwards [ht,ht'.eventually (Iio_mem_nhds zero_lt_one),smoothing_decay hv A,
    displacement_decay hl A,absorbed he hu hvu A] with s hb h₀ h₁ h₂ h₃
  refine ⟨cutoff w s,radius (2*v) s,hu,radius_large (by positivity) s,cube hvw s,
    le_of_lt h₀,h₁,h₂,h₃,?_⟩
  intro hs n hn h p hk
  obtain ⟨J,hJ,hb'⟩ := hb hs n hn h p (hk.mono (by linarith))
  exact (band_error hs (Nat.le_add_right s n) hJ δ_pos δ_lt h p _).trans hb'

lemma Ready.one (t : Ready ε u v A C s F R) (hs : 0 < s) (hn : u*s ≤ n)
    (hk : Fits v s h p) : FourierError hs n h p F ≤ 1 :=
  (t.band hs n hn h p hk).trans t.decay

lemma Fits.one (h p : ℕ) : 1 ≤ (K h p:ℝ) :=
  by exact_mod_cast (show 1 ≤ K h p from K_pos _ _)

lemma two (h : ℕ) (hp : 0 < p) : 2 ≤ (K h p:ℝ) := by
  have ht := N_mono (show 1 ≤ p from hp)
  have hn : N p ≤ K h p := Nat.le_mul_of_pos_left _ (M_pos _)
  exact_mod_cast (show 2 ≤ K h p from ht.trans hn)

lemma Ready.grid_cost (t : Ready ε u v A C s F R) (hk : Fits v s h p) :
    (K h p:ℝ) / R ≤ loss A s :=
  (div_le_div_of_nonneg_right hk (zero_le_one.trans t.smooth)).trans t.grid

lemma Ready.displacement (t : Ready ε u v A C s F R) (hk : Fits v s h p) :
    (N p:ℝ) / N s ≤ loss A s :=
  (div_le_div_of_nonneg_right hk.binary (by positivity)).trans t.shift

end

end Collatz.Precision
