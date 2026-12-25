module

public import Collatz.Exchange.Coordinates
public import Collatz.Exchange.FreeWord
public import Collatz.Fourier.Triple

/-!
# Conditional Fourier and interval estimates without a fixed initial bit

All d original positions are free. We encode them in a word with one
additional initial one, use the fixed matching at size (s+1,d+1), and
pass to the frequency subfamily 3k. No split by the first one is needed.
-/

@[expose] public section

namespace Collatz.Exchange.FreeWord

open Finset Filter Rees Fourier Matching Matching.Fibres GapLaw Precision Real

noncomputable section

variable {d s h p : ℕ} {ε B A u v U e : ℝ}

/-- One error bounds a full sum of absolute values and all rotations.
Only the support of the current cell matters. -/
def Controls (P : Sample Word) (d s h p : ℕ) (u v e : ℝ) : Prop :=
  ∀ x : Word → ℝ,
    (∀ W ∈ P.labels, |(localWord d W).X s h p - x W| ≤ 1/(N s:ℝ)) →
    P.error x (cutoff u d) ≤ e ∧
    ∀ a w r : ℝ, 0 ≤ a → 1/radius v d ≤ w → a+w ≤ 1 →
    ∀ D : Word → Prop,
    (∀ W ∈ P.labels, a < Sample.rotate (x W) r → Sample.rotate (x W) r < a+w → D W) →
    (∀ W ∈ P.labels, D W → a ≤ Sample.rotate (x W) r ∧ Sample.rotate (x W) r ≤ a+w) →
    |P.prob D - w| ≤ w*e

theorem target_near (hs : 0 < s) (d h p : ℕ) (W : Word) :
    |(localWord d W).X s h p - (localWord d W).Y s h p| ≤ 1/(N s:ℝ) := by
  obtain ⟨ha,hb⟩ := (localWord d W).compare hs h p
  rw [abs_sub_comm,abs_of_pos ha]
  have hn := N_real s
  have hk : (1:ℝ) ≤ K h p := by exact_mod_cast (show 1 ≤ K h p from K_pos h p)
  exact hb.le.trans (one_div_le_one_div_of_le hn (le_mul_of_one_le_right hn.le hk))

lemma subband (hu : 0 < u) (hu' : 2*u ≤ U)
    (hc : radius u d / radius (2*u) d ≤ GapLaw.loss A d)
    (ht : 3*GapLaw.loss A d ≤ 1) :
    3 * ⌊radius u d⌋₊ ≤ ⌊radius U (d+1)⌋₊ := by
  have hn := radius_pos (2*u) d
  have hv := radius_pos u d
  have hs : 3 * radius u d ≤ radius (2*u) d := by
    have : radius u d / radius (2*u) d ≤ 1/3 := by linarith
    linarith only [(div_le_iff₀ hn).mp this]
  apply Nat.le_floor
  push_cast
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le hv.le) (by norm_num : (0:ℝ) ≤ 3)).trans
    (hs.trans ((radius_mono hu' d).trans ?_))
  rw [radius_eq,radius_eq]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ d) (by linarith)

lemma control_of_sum (P : Sample Word) (hv : 0 < v) (hu : 6*v ≤ u)
    (hc : radius v d / radius (2*v) d ≤ GapLaw.loss A d) (he : 0 ≤ e)
    (hb : ∀ x : Word → ℝ, (∀ W ∈ P.labels, |(localWord d W).X s h p - x W| ≤ 1/(N s:ℝ)) →
      P.error x (cutoff u d) ≤ e) :
    Controls P d s h p u v (BlockLaw.budget e (GapLaw.loss A d)) := by
  have hL : 0 ≤ GapLaw.loss A d := by unfold GapLaw.loss; positivity
  intro x hx
  have he' := hb x hx
  constructor
  · exact he'.trans (le_add_of_nonneg_right (by positivity))
  intro a w r ha hw hb' D hi ho
  have hr := radius_pos v d
  have hr' := radius_pos (2*v) d
  have hpos := (one_div_pos.mpr hr).le.trans hw
  have hl : 1 / radius (2*v) d ≤ w * GapLaw.loss A d := by
    have ht := mul_le_mul hw hc (by positivity) hpos
    rw [show 1 / radius v d * (radius v d / radius (2*v) d) = 1 / radius (2*v) d by
      field_simp] at ht
    exact ht
  have hzero : ∀ W ∈ P.labels, |x W - x W| ≤ 1/radius (2*v) d := by
    intro W _
    rw [sub_self,abs_zero]
    positivity
  apply (P.translated x _ (radius_large (by positivity) _) (cube hu d)
    x hzero r a w ha hpos hb' D hi ho).trans
  have hh := P.error_nonneg x (cutoff u d)
  unfold BlockLaw.budget
  calc
    _ ≤ w * e + 6 * (w * GapLaw.loss A d) * (1+e) :=
      add_le_add (mul_le_mul_of_nonneg_left he' hpos)
        (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
          (add_le_add le_rfl he') (by positivity) (by positivity))
    _ = _ := by ring

theorem conditional_free (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (hb : 0 < B) (ha : 0 < A) :
    ∃ u v C : ℝ, 0 < u ∧ 0 < v ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∀ s : ℕ, ε*d ≤ (s:ℝ) → (s:ℝ) ≤ (1-ε)*d →
      ∃ J, DisjointPairs (d+1) J ∧ ∀ h p : ℕ, (h:ℝ) ≤ B*d → (p:ℝ) ≤ B*d →
        ∀ (β : Type) [DecidableEq β] (g : Word → β), Stable J g →
        ∃ e : Cell (s+1) (d+1) g → ℝ, (∀ t, 0 ≤ e t) ∧
          (∑ t, mass g t * e t) ≤ C * GapLaw.loss A d ∧
          ∀ t, Controls (law g t) d s h p u v (e t) := by
  obtain ⟨U,V,C,hU,_,hC,H⟩ :=
    BlockLaw.conditional_coordinates lines logs (show 0 < ε/2 by positivity) hb ha
  obtain ⟨D,hD⟩ := eventually_atTop.mp H
  obtain ⟨u,hu,_,hu₀,hu'⟩ := shrink (show 0 < ε/3 by positivity) hU
  obtain ⟨v,hv,_,_,hv'⟩ := shrink one_pos hu
  refine ⟨u,v,C+4*π+12,hu,hv,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_gt_atTop (0:ℕ),smoothing_decay hu A,
    smoothing_decay hv A,make_small ha one_pos 3,make_small ha one_pos (C+4*π)]
    with d hd hd' hsu hsv hsm hsm'
  intro s hlo hhi
  have hd₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have hd₂ : (0:ℝ) < d := by positivity
  have hs : 0 < s := by exact_mod_cast (mul_pos he hd₂).trans_le hlo
  have ht : s+1 ≤ d+1 := by
    have hsd : s ≤ d := by exact_mod_cast hhi.trans (show (1-ε)*d ≤ (d:ℝ) by nlinarith)
    omega
  obtain ⟨J,hm,hJ⟩ := hD (d+1) (by omega) (s+1)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  refine ⟨J,hm,?_⟩
  intro h p hh hp β inst g hg
  obtain ⟨e,he₀,hmean,hw⟩ := hJ h p (by push_cast; linarith) (by push_cast; linarith) β g hg
  let b := fun t : Cell (s+1) (d+1) g => e t + 4*π*GapLaw.loss A d
  have hL := loss_pos A hd'
  have bpos (t) : 0 ≤ b t := add_nonneg (he₀ t) (by positivity)
  have hmean' : (∑ t, mass g t * b t) ≤ (C+4*π) * GapLaw.loss A d := by
    simp only [b,mul_add,sum_add_distrib,← sum_mul,mass_one (Nat.succ_pos s) ht,one_mul]
    have hle : GapLaw.loss A (d+1) ≤ GapLaw.loss A d :=
      one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ d) ha.le)
    linarith only [hmean,mul_le_mul_of_nonneg_left hle hC.le]
  refine ⟨fun t => BlockLaw.budget (b t) (GapLaw.loss A d),?_,
    BlockLaw.average_budget (Nat.succ_pos _) ht b hL.le hsm' hmean',?_⟩
  · intro t
    have := bpos t
    unfold BlockLaw.budget
    positivity
  intro t
  apply control_of_sum _ hv hv' hsv (bpos t)
  intro x hx
  let y := fun W => (schedule (d+1) W).X (s+1) h p
  let z := fun W => (localWord d W).X s h p
  have hy : (law g t).error y (cutoff U (d+1)) ≤ e t :=
    (hw t).2 y (fun _ hW => BlockLaw.left_near (Nat.succ_pos s) _ _ _ _ (Fibres.mem hW))
  have hz : (law g t).error z (cutoff u d) ≤ e t :=
    (Sample.triple_error (P := law g t) (y := y) (x := z)
      (fun _ hW => triple hs (Fibres.mem hW) h p)
      (subband hu (show 2*u ≤ U by linarith) hsu hsm)).trans hy
  apply ((law g t).move_error hx (by positivity) (Nat.floor_le (radius_pos u d).le)).trans
  have hlen := (mul_le_mul_of_nonneg_right (show 3*u ≤ ε by linarith) hd₂.le).trans hlo
  rw [mul_assoc (4*π)]
  exact add_le_add hz (mul_le_mul_of_nonneg_left (BlockLaw.squared_budget hlen hsu)
    (by positivity))

end

end Collatz.Exchange.FreeWord
