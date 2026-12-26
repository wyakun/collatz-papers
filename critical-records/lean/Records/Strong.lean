module

public import Records.CubePrice
public import Records.ClockChoice

/-! Uniform cube-root drift for actual competing paths. No Diophantine input is used. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Scale
variable {κ α : ℝ}

/-- Lemma 8.3 with an exponential bound. One past event suffices for all
durations, margins, representatives, veto paths and choices of suffix.
The numerical data simultaneously satisfy the budgets used in (V). -/
theorem strong_drift (hκ : 0 < κ) (hα : 0 < α) (hu : α ≤ 1) :
    ∃ C v s : ℝ, 0 < C ∧ 0 < v ∧ 0 < s ∧
      ∀ᶠ n : ℕ in atTop, ∃ z : Params, Good (α/5000) κ C n z ∧
        let m := ⌊α*n/100⌋₊
        let p := ⌊α*n/4⌋₊
        let l := m/2
        ∃ A : Bits l → Prop, prob slope A ≤ 3*exp (-v*root n) ∧
        ∀ {S X Z k D j : ℕ} {t : ℝ} {w : Bits S}, n ≤ S → (S:ℝ) ≤ 3*n →
          screen n p m (m/10) t z.B z.U z.ε w →
          witness n m t z.ε w X Z k D →
          j < S → oddCount X j+k=n → T^[j] X%2=1 → S < j+D+z.L →
          ¬ A (front l w) → excess l j D X Z w ⌈s*root n⌉₊ := by
  let δ := α/5000
  let c := δ/100
  let v := min speed (c^2*δ)
  have hd : 0 < δ := by unfold δ; positivity
  have hc : 0 < c := by unfold c; positivity
  have hv : 0 < v := lt_min speed_pos (by positivity)
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hs := neg_pos.mpr (log_neg slope_bias.1 slope_bias.2)
  obtain ⟨C,F,hC,hF,H⟩ := choose_bounded hκ hd
  refine ⟨C,v,speed/tilt,hC,hv,div_pos speed_pos tilt_pos,?_⟩
  filter_upwards [H,clocks hα hu,root_large 1,root_large (1/c),root_large (2*c),
    root_large (tilt/v),root_large ((2*v+2*log 3)/(-log Rates.slope*(20*c))),
    log_root hv hF,log_root h₂ hF] with n hz hcl hy hcy hu' ht hh hv' hf
  obtain ⟨z,hz,hw⟩ := hz
  refine ⟨z,hz,?_⟩
  intro m p l
  let J := m/10
  change Clocks δ α n p m J l ⌊α*n/8⌋₊ at hcl
  have hp := zero_lt_one.trans_le hy
  have hl : l ≤ n := by have := hcl.lle; have := hcl.small; omega
  rw [div_le_iff₀ hc,mul_comm] at hcy
  rw [div_le_iff₀ hv,mul_comm] at ht
  rw [div_le_iff₀ (by positivity),mul_comm (root n)] at hh
  have ha : tiltAt c (root n) ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith only [hu'])
  have he := cube_price hc hy (root_pow n) hcl.first hl hw hv' ht
    (min_le_left _ _) (min_le_right _ _) ha hh
  refine ⟨_,he,?_⟩
  intro S X Z k D j t w hS hs' hscr hwit hj hk ho hL ha'
  have hold := hz.short hcl hs'
  have hnew : ShortBudget S n m J l z.L z.E (lengthAt c (root n)) ⌈root n⌉₊
      z.H z.R (z.u J) z.B z.U z.ε (tiltAt c (root n)) := by
    refine ⟨hold.positive,hold.eps,hold.protect,?_,hold.box,hold.lower,hold.upper,
      hold.reverse,hold.span,strong_diag hc hy hcy (root_pow n) hl ((components hw hl).2.2.2 S hs') hf⟩
    have hb := many_trials hc (show 100*c=δ by unfold c; ring) hy hcy (root_pow n)
    have hh' := hz.Lsmall
    unfold Params.H at hh'
    push_cast at hh'
    unfold Params.u
    exact_mod_cast (show 2*(J:ℝ)+z.E+z.L+(⌈root n⌉₊:ℝ)*lengthAt c (root n) ≤ (l:ℝ) by
      linarith only [hh',hb,hcl.slack])
  exact prefix_drift hnew hcl.positive (hl.trans hS) hscr hwit hj hk ho hL ha'

end
end Collatz.B2
