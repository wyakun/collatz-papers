module

public import Collatz.Fluctuations.Local
public import Collatz.Fluctuations.Parameters

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Real Rates Bridge

noncomputable section

variable {q u : ℝ} {c w : ℕ → ℝ}

/-- The two hypotheses in the mesh lemma imply the pointwise interior condition. -/
theorem mesh_of_growth (hw : Tendsto w atTop atTop)
    (hc : Tendsto (fun t => c t / w t) atTop atTop) : Mesh c w := by
  refine ⟨hw,fun x => ?_⟩
  filter_upwards [hw.eventually (eventually_gt_atTop 0),
    hc.eventually (eventually_ge_atTop (-x))] with t ht hh
  have he := (le_div_iff₀ ht).mp hh
  linarith

/-- Integer counts are allowed in the local limit. Their feasibility follows from
the scaling hypothesis. -/
theorem moving_binomial (hq : Bias q) (j : ℕ → ℤ)
    (h : Tendsto (fun n : ℕ => ((j n : ℝ)-n*q)/√n) atTop (𝓝 u)) :
    Tendsto (fun n : ℕ => √((n:ℝ)+1) *
      prob q (fun b : Bits n => (count b : ℤ) = j n)) atTop
        (𝓝 (1/√(varBit q)*phi (u/√(varBit q)))) := by
  have hr : Tendsto (fun n => (j n : ℝ)/n) atTop (𝓝 q) := by
    have ht := (h.div_atTop sqrt_grows).add_const q
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_div,← sq,sq_sqrt (by positivity)]
    field_simp
    ring
  have hj : ∀ᶠ n in atTop, 0 ≤ j n ∧ j n ≤ n := by
    filter_upwards [hr.eventually (Ioo_mem_nhds hq.1 hq.2),
      eventually_gt_atTop 0] with n hh hn
    have hn' : 0 < (n:ℝ) := by positivity
    have hl := (lt_div_iff₀ hn').mp hh.1
    have hu := (div_lt_iff₀ hn').mp hh.2
    rw [zero_mul] at hl
    rw [one_mul] at hu
    exact ⟨by exact_mod_cast hl.le, by exact_mod_cast hu.le⟩
  let k (n : ℕ) := (j n).toNat
  have hk : ∀ᶠ n in atTop, k n + (n-k n) = n := by
    filter_upwards [hj] with n hn
    unfold k
    omega
  have hd : Tendsto (fun n => distance q n (k n)) atTop (𝓝 u) := by
    apply h.congr'
    filter_upwards [hj] with n hn
    have he : ((k n):ℝ) = j n := by exact_mod_cast Int.toNat_of_nonneg hn.1
    rw [distance,he]
  have hv := varBit_pos hq
  have hs := atom_gaussian hq tendsto_id (l := fun n => n-k n) (k := k) hk hd
  have he : 1/√(varBit q)*phi (u/√(varBit q)) =
      density q * exp (-u^2/(2*varBit q)) := by
    rw [density,phi,div_pow,sq_sqrt hv.le,sqrt_mul (by positivity : 0 ≤ 2*π),
      show -(u^2 / varBit q)/2 = -u^2/(2*varBit q) by ring]
    ring
  rw [he]
  apply hs.congr'
  filter_upwards [hj] with n hn
  refine congrArg (√((n:ℝ)+1) * ·) ?_
  unfold Rates.atom
  apply prob_congr
  intro b
  unfold k
  omega

end

end Collatz.Fluctuations
