module

public import Records.Moderate
public import Records.FarTail

/-! Proposition 8.9. The tail estimate is uniform over all intercept thresholds. The constants fixing the precision and the exponent precede the band width. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Tails
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

open Rees
open GapLaw (radius)
variable {α K c D C δ P η U w : ℝ} {n S : ℕ} {cs : List Cut}

lemma near_absorb (hC : 0 < C) (hn : 0 < n) (hw : 0 ≤ w)
    (hP : 0 < P) (ht : δ ≤ 1/P) (he : δ ≤ η)
    (hU : 0 ≤ U) (hu : U ≤ P*log n) :
    C*w*(db n*exp (-η*U)+Scale.unit n) ≤ 26*C*w*db n*exp (-δ*U) := by
  have hd := decay_pos n
  have hx : δ*U ≤ log n := by
    apply (mul_le_mul_of_nonneg_right ht hU).trans
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hP,mul_comm]
    exact hu
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg he) hU)) hd.le) (unit_le hn hx)
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ C*w by positivity)).trans (le_of_eq (by ring))

theorem tail_probability (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hα : 0 < α) (hu : α ≤ 1) (hK : 0 < K) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ S ∈ Band.slots D n, ∀ cs : List Cut, Windows α K n S cs →
      1/radius c n ≤ volume cs → ∀ (o : Sides) (H : ℝ), 1 ≤ H →
      prob slope (large o cs n H (S := S)) ≤
        C*volume cs*db n*H^(-δ) := by
  obtain ⟨c,η,hc,hη,h⟩ := moderate_range lines logs hα hu hK
  obtain ⟨d,ε,P,A,hd,hε,hP,hA,h'⟩ := large_range lines logs hα hu hK
  let δ := min η (min (1/P) ε)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨min c d,δ,lt_min hc hd,hδ,?_⟩
  intro D hD
  obtain ⟨C,hC,h⟩ := h D hD
  refine ⟨max (26*C) A,by positivity,?_⟩
  filter_upwards [h,h' D hD,eventually_gt_atTop 0] with n h h' hn
  intro S hS cs hw hv o H hH
  have hpos := (div_pos one_pos (GapLaw.radius_pos _ _)).trans_le hv
  have hp := decay_pos n
  have hx := log_nonneg hH
  have hh : 0 < H := one_pos.trans_le hH
  rw [rpow_def_of_pos hh,mul_comm (log H),← exp_log hh] -- restore H in the probability below
  rw [log_exp]
  rcases le_total (log H) (P*log n) with h₁|h₁
  · apply (h _ hS cs hw (lower_precision (min_le_left _ _) hv) o _ hx).trans
    apply (near_absorb hC hn hpos.le hP
      ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _) hx h₁).trans
    gcongr
    exact le_max_left _ _
  apply (h' _ hS cs hw (lower_precision (min_le_right _ _) hv) o _ h₁).trans
  apply mul_le_mul _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))) hx)) (exp_pos _).le
    (by positivity)
  gcongr
  exact le_max_right _ _

/-- Proposition 8.9 with a strong inequality also valid on 1 ≤ H < 2. -/
theorem intercept_tail (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hα : 0 < α) (hu : α ≤ 1) (hK : 0 < K) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ S ∈ Band.slots D n, ∀ cs : List Cut, Windows α K n S cs →
      1/radius c n ≤ volume cs → ∀ (o : Sides) (H : ℝ), 1 ≤ H →
      (multiplicity (large o cs n H (S := S)):ℝ) ≤
        C*volume cs*Band.size n*H^(-δ) := by
  obtain ⟨c,δ,hc,hδ,h⟩ := tail_probability lines logs hα hu hK
  refine ⟨c,δ,hc,hδ,?_⟩
  intro D hD
  obtain ⟨C,hC,h⟩ := h D hD
  refine ⟨C*exp (Band.distortion D),by positivity,?_⟩
  filter_upwards [h,Band.slots_large hD] with n h hs
  intro S hS cs hw hv o H hH
  have ht := h S hS cs hw hv o H hH
  rw [fixed_mass (n := n) (fun _ hx => hx.1.1)] at ht
  have hu := (zero_le_one.trans hH)
  have hp := decay_pos n
  have hh := (div_pos one_pos (GapLaw.radius_pos _ _)).trans_le hv
  apply ((le_div_iff₀ (wordMass_pos n S)).mpr ht).trans
  rw [div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left (Band.inverse_sandwich (hs S hS).1 hS).2
    (by positivity)).trans
  exact le_of_eq (by unfold Band.size; ring)

end Tails

end
end Collatz.B2
