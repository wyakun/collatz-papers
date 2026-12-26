module

public import Records.BandMass
public import Records.HighOrbit
public import Records.PlungeScale

/-! Testing the enlarged orbits. The cost of irregular blocks is charged once, before the volume factor is extracted. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Tails
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

open Rees
open GapLaw (radius)
variable {α K c D V C η U : ℝ} {n S r : ℕ} {cs : List Cut} {M : MatchingAt}

lemma covered (g : Layout S cs) (M : MatchingAt) (o : Sides) (n : ℕ) (U : ℝ) :
    prob slope (large o cs n (exp U) (S := S)) ≤ prob slope (fun x => ¬g.regular x) +
      prob slope (fun x => inflated g M n U x ∧ tests o cs n x) := by
  apply Band.cover₂
  rintro x ⟨hx,ht,he⟩
  by_cases hr : g.regular x
  · have hh := (g.same_equiv M).refl x
    exact .inr ⟨⟨hr,hx.1,⟨x,hh,hx⟩,x,hh,he.not_ge⟩,ht⟩
  exact .inl hr

lemma moderate_add {g : Layout S cs} (o : Sides)
    (hn : 0 < n) (hs : n ≤ S) (hw : 0 < volume cs) (hr : cs.length ≤ r)
    (hC : 0 < C) (hv : 0 < V)
    (hi : prob slope (fun x => ¬g.regular x) ≤ cs.length*(volume cs * Scale.unit n))
    (hm : prob slope (inflated g M n U) ≤ C * db S * exp (-η*U))
    (hh : |prob slope (fun x => inflated g M n U x ∧ tests o cs n x) -
      volume cs * prob slope (inflated g M n U)| ≤ blockError V n cs) :
    prob slope (large o cs n (exp U) (S := S)) ≤
      (r + 2^r*V + C)*volume cs*(db n * exp (-η*U)+Scale.unit n) := by
  have hu : 0 < Scale.unit n := exp_pos _
  have hp := decay_pos n
  have ha := (abs_le.mp hh).2.trans ((Scale.block_bound hv hn hw.le hr).trans
    (mul_le_mul_of_nonneg_left (Scale.loss_unit hn) (by positivity)))
  have hb := hi.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hr : (cs.length:ℝ) ≤ r) (by positivity))
  have ht := mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (decay_antitone hs) hC.le) (exp_pos _).le)) hw.le
  apply (covered g M o n U).trans
  linarith only [ha,hb,ht,
    show 0 ≤ (r+2^r*V) * volume cs * db n * exp (-η*U) by positivity,
    show 0 ≤ C*volume cs*Scale.unit n by positivity]

theorem moderate_range (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hα : 0 < α) (hu : α ≤ 1) (hK : 0 < K) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ S ∈ Band.slots D n, ∀ cs : List Cut, Windows α K n S cs →
      1/radius c n ≤ volume cs → ∀ (o : Sides) (U : ℝ), 0 ≤ U →
      prob slope (large o cs n (exp U) (S := S)) ≤
        C*volume cs*(db n * exp (-η*U)+Scale.unit n) := by
  let δ := α/5000
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hm,c,V,hc,hv,h⟩ := grouped_linear lines logs hδ hK (by norm_num : (0:ℝ)<8)
  obtain ⟨η,hη,hi⟩ := inflated_bound
  refine ⟨min c (Scale.cap δ),η,lt_min hc (Scale.cap_pos hδ),hη,?_⟩
  intro D hD
  obtain ⟨C,hC,hb⟩ := hi _ (mul_nonneg hD (log_pos (by norm_num : (1:ℝ)<2)).le)
  let r := ⌈3/α⌉₊
  refine ⟨r+2^r*V+C,by positivity,?_⟩
  filter_upwards [h,Scale.tails hδ,Scale.clocks hα hu,Band.slots_large hD,
    eventually_gt_atTop 0] with n h ht hcl hs hn
  intro S hS cs hw hp o U hU
  obtain ⟨hs₁,hs₂⟩ := hs _ hS
  obtain ⟨hnum,g,hg,_⟩ := hw.layout hα hn hcl.fit hcl.start (hcl.space.trans hs₁)
  have hr : cs.length ≤ r := Scale.number hα hn hnum hs₂
  have hir := (g.irregular hg).trans (mul_le_mul_of_nonneg_left
    (ht.2 _ (lower_precision (min_le_right _ _) hp)) (Nat.cast_nonneg _))
  have hm' := hb g hm hn (duration_log (Band.in_slots.mp hS)) hU
  have hh := h g hg (lower_precision (min_le_left _ _) hp) o (inflated g M n U)
    g.missed_accept (fun _ hx => hx.2.1)
  exact moderate_add o hn hs₁ (g.width hg).1 hr hC hv hir hm' hh

end Tails

end
end Collatz.B2
