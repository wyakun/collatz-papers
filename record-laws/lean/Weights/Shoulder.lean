module

public import Weights.Partition

/-! A neighbourhood on both sides of the second transition, with no finite or Diophantine inputs. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Bridge (decay decay_pos)
variable {s a k c : ℝ} {n S : ℕ}

lemma weak_slice (g : B2.Gauge (1/4)) (ha : 0 < a) (hu : a ≤ g.κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n S : ℕ, 0 < n → n ≤ S →
      prob slope (actual n 0 (S := S)) ≤ C*decay n*exp (a*distance n S) := by
  have hsl : exp (a*(2*(g.R+1))) * g.δ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hu (by have := g.hR; positivity))) g.hδ.1.le) g.slack
  let g' : B2.Gauge (1/4) := {g with κ := a, hκ := ha, slack := hsl}
  obtain ⟨C,hC,h⟩ := g'.endpoint
  refine ⟨C,hC,?_⟩
  intro n S hn hs
  apply le_trans _ ((h S 0 (distance n S) 0 le_rfl).trans _)
  · apply prob_mono slope_bias
    intro w hw
    exact ⟨actual_live hn hw,at_level (in_wordsAt.mpr hw),0,Nat.zero_le _,by simp [level]⟩
  simp only [g',add_zero,mul_one,sub_zero]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (decay_antitone hs) hC.le) (exp_pos _).le

lemma exp_reprice {w : Bits S} (hw : w ∈ wordsAt n S c) (s : ℝ) :
    price s ^ S = scaleAt s n * (wt slope w * exp (-((critical-s)*log 3)*distance n S)) := by
  rw [reprice s n S,tilt_bit,at_level hw,mul_assoc (scaleAt s n),
    mul_assoc (price theta ^ S),← exp_add]
  have hp : p * log 3 = P := div_mul_cancel₀ _ log3pos.ne'
  rw [critical_eq,← hp]
  ring_nf

lemma prob_near (g : B2.Gauge (1/4)) (hk : 0 < k) (hu : 2*k ≤ g.κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n S : ℕ, 0 < n → n ≤ S →
      prob slope (actual n 0 (S := S)) * exp (-k*distance n S) ≤
        C*decay n*exp (-(k/2)*|distance n S|) := by
  obtain ⟨A,hA,ha⟩ := weak_slice g (show 0 < k/2 by positivity) (by linarith)
  obtain ⟨B,hB,hb⟩ := weak_slice g (by positivity) hu
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro n S hn hs
  have hd := decay_pos n
  rcases le_total 0 (distance n S) with h|h
  · apply (mul_le_mul_of_nonneg_right (ha n S hn hs) (exp_pos _).le).trans
    rw [mul_assoc,← exp_add,abs_of_nonneg h,show k/2*distance n S + -k*distance n S =
      -(k/2)*distance n S by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
      (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right (hb n S hn hs) (exp_pos _).le).trans
  rw [mul_assoc,← exp_add,abs_of_nonpos h]
  apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)
    (exp_le_exp.mpr (by linarith [mul_nonpos_of_nonneg_of_nonpos hk.le h])) (exp_pos _).le
  exact mul_nonneg (hA.le.trans (le_max_left _ _)) hd.le

lemma near_upper (g : B2.Gauge (1/4)) (hs : s < critical) (hu : 2*((critical-s)*log 3) ≤ g.κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Z s 0 n ≤ C*orderAt s n := by
  let k := (critical-s)*log 3
  have hk : 0 < k := mul_pos (sub_pos.mpr hs) log3pos
  obtain ⟨C,hC,h⟩ := prob_near g hk hu
  have hg := geom_pos (mul_pos (show 0 < k/2 by positivity) slope_bias.1)
  refine ⟨C*(2*geom (k/2*Rates.slope)),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hd := decay_pos n
  have hp := scaleAt_pos s n
  rw [Z,sum_words hn (le_refl 0) (fun S _ => price s ^ S)]
  apply le_trans (b := ∑ S ∈ times n 0,
    scaleAt s n * (C*decay n*exp (-(k/2)*|distance n S|)))
  · refine sum_le_sum fun S hS => ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (h n S hn (in_times hS)) hp.le)
    rw [prob_actual,sum_mul,mul_sum]
    exact sum_le_sum fun w hw => (exp_reprice hw s).le
  rw [← mul_sum,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (lattice_geom (Nat.cast_nonneg n) slope_bias.1 (by positivity : 0 < k/2) (times n 0))
    (mul_pos hC hd).le) hp.le).trans_eq (by unfold orderAt; ring)

theorem near_transition :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ p/2 ∧ ∀ s : ℝ, critical-δ ≤ s → Law s (model s) := by
  obtain ⟨g⟩ := B2.gauge_exists (by norm_num : (0:ℝ) < 1/4)
  have hp := p_bias.1
  have hg := g.hκ
  have ht := log3pos
  refine ⟨min (p/2) (g.κ/(2*log 3)),lt_min (by positivity) (by positivity),min_le_left _ _,?_⟩
  intro s hs
  unfold model
  rcases lt_trichotomy s critical with hl|rfl|hr
  · have hs' : 0 < s := by linarith [min_le_left (p/2) (g.κ/(2*log 3)),critical_eq,theta_pos]
    have hu : critical-s ≤ g.κ/(2*log 3) := by linarith [min_le_right (p/2) (g.κ/(2*log 3))]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2*log 3)] at hu
    obtain ⟨D,u,l,_,ht₀,hl₀,low⟩ := band_exists
    simp only [ite_eq_left hl]
    exact law_of_estimates hs' (fun n => (orderAt_pos _ _).le) ht₀ (band_lower low ht₀ hl₀ hs')
      (near_upper g hl (by linarith))
  · simpa only [lt_self_iff_false,ite_false,ite_true] using critical_law
  simpa only [not_lt.mpr hr.le,hr.ne',ite_false] using right_law hr

end
end Collatz.Weights
