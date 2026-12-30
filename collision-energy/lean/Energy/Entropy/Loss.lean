module

public import Energy.Entropy.Rare

@[expose] public section

/-! A cap at an exponentially small tilted weight loses o(1) per level.
The fixed cutoff uses uniform integrability of the interaction. -/

namespace Energy.Entropy
open Real Finset Filter Topology
noncomputable section

open Overlap (loss loss_step)

lemma loss_point {x M δ : ℝ} (hx : 0 < x) (hM : 1 ≤ M) (hd : 0 < δ) (n v : ℕ) :
    loss (x^(n+1)) n v ≤ M * rare x M (n+1) v + 1/M^δ * off n v ^ (1+δ) := by
  have hj := off_nonneg n v
  have ht := tilt_nonneg (n+1) v
  have h0 := zero_lt_one.trans_le hM
  have hr := (rare_bounds x M (n+1) v).1
  have ha : 0 ≤ 1/M^δ * off n v ^ (1+δ) := by positivity
  unfold loss
  have hl := sub_le_self (off n v) (le_min hj (show 0 ≤ x^(n+1)*tilt (n+1) v by positivity))
  rcases le_or_gt M (off n v) with h|h
  · exact le_add_of_nonneg_of_le (mul_nonneg h0.le hr) (hl.trans (power_cut hj hM hd h))
  apply le_add_of_le_of_nonneg _ ha
  rcases le_or_gt (off n v) (x^(n+1)*tilt (n+1) v) with hc|hc
  · rw [min_eq_left hc,sub_self]
    exact mul_nonneg h0.le hr
  have hv : v%3 ≠ 0 := by
    intro hv
    have h' : off n v ≤ rho (n+1) v^2 :=
      sub_le_self _ (send_nonneg (by norm_num) (by norm_num) _ (fun _ => sq_nonneg _) v)
    rw [rho_zero_nonunit _ hv] at h'
    linarith [mul_nonneg (pow_pos hx (n+1)).le ht]
  rw [rare,ite_eq_left (And.intro hv (hc.trans h).le),mul_one]
  exact hl.trans h.le

theorem loss_small (hp : PairMoment) {θ x ε : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (hf : Regular θ) (hx : 0 < x) (hd : divergence θ < log x) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, rowMean (n+1) (loss (x^(n+1)) n) ≤ ε := by
  obtain ⟨δ,hδ,B,hB,hbound⟩ := hp
  let D := 2^(1+δ)/3 * B
  have hq (i : ℕ) : rowMean (i+1) (fun v => off i v ^ (1+δ)) ≤ D :=
    (off_power (by linarith : 1 ≤ 1+δ) i).trans
      (mul_le_mul_of_nonneg_left (hbound i) (by positivity))
  have hz : Tendsto (fun M : ℝ => D/M^δ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hδ)
  obtain ⟨M,hM,hm⟩ := ((eventually_ge_atTop 1).and
    (hz.eventually_lt_const (half_pos he))).exists
  have hM0 := zero_lt_one.trans_le hM
  have hr := rare_small hθ hf hx hd hM0 (div_pos (half_pos he) hM0)
  filter_upwards [((tendsto_add_atTop_nat 1).eventually hr)] with n hn
  apply (mean_le (n+1) (loss_point hx hM hδ n)).trans
  rw [mean_add,mean_mul,mean_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left hn hM0.le)
    (mul_le_mul_of_nonneg_left (hq n) (show 0 ≤ 1/M^δ by positivity))).trans
  rw [mul_div_cancel₀ _ hM0.ne',one_div,inv_mul_eq_div]
  linarith only [hm]

lemma larger_cap {a b : ℝ} (h : a ≤ b) (n : ℕ) : overlap a n ≤ overlap b n :=
  mean_le n fun v => min_le_min le_rfl (mul_le_mul_of_nonneg_right h (tilt_nonneg n v))

lemma accumulated (hp : PairMoment) {θ x ε : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (hf : Regular θ) (hx : 1 < x) (hd : divergence θ < log x) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      collision n - overlap (1+n*x^n) n ≤ B + n*ε := by
  have h0 := zero_lt_one.trans hx
  obtain ⟨K,hK⟩ := eventually_atTop.1 (loss_small hp hθ hf h0 hd he)
  refine ⟨|collision K|,abs_nonneg _,eventually_atTop.2 ⟨K,fun n hn => ?_⟩⟩
  induction n, hn using Nat.le_induction with
  | base =>
    exact (sub_le_self _ (overlap_nonneg (by positivity) K)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
  | succ n hn ih =>
    have h1 := (loss_step (1+n*x^n) (x^(n+1)) n).trans (add_le_add ih (hK n hn))
    have h2 : 1+n*x^n+x^(n+1) ≤ 1+((n+1:ℕ):ℝ)*x^(n+1) := by
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx.le n.le_succ) (Nat.cast_nonneg n))) le_rfl
    have h3 := larger_cap h2 (n+1)
    rw [Nat.cast_succ] at h3 ⊢
    linarith only [h1,h3]

end
end Energy.Entropy
