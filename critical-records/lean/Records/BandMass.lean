module

public import Records.BandScale

/-! Theorem 1.2. The count of records in the band and their natural density, with one duration carrying a positive fraction of the count. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {n S : ℕ} {D u c : ℝ}

lemma upper_number (g : Gauge (1/4)) (hn : 0 < n) (hs : n ≤ S) (h : S ∈ slots D n)
    (u : ℝ) : number n S u ≤ liveC g * exp (g.κ*D) * exp (distortion D) * size n := by
  have hd : 0 ≤ D := (abs_nonneg _).trans (in_slots.mp h)
  have he : (n:ℝ)-S*slope ≤ D := by
    have hl := (abs_le.mp (duration_log (in_slots.mp h))).2
    apply (mul_le_mul_iff_left₀ log3).mp
    rw [sub_mul,mul_assoc,show Rates.slope*log 3 = log 2 from div_mul_cancel₀ _ log3.ne']
    exact hl.trans (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by norm_num)) hd)
  have hc := liveC_pos g
  have ht := record_upper g hn S u
  have hm : prob slope (actual n u (S := S)) ≤ liveC g*exp (g.κ*D)*db n :=
    ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he g.hκ.le)) hc.le)
      (decay_antitone hs) (decay_pos _).le (by positivity))
  rw [number_exact]
  apply (mul_le_mul hm (inverse_sandwich hs h).2 (inv_pos.mpr (wordMass_pos n S)).le
    (mul_nonneg (by positivity) (decay_pos n).le)).trans
  exact le_of_eq (by unfold size; ring)

lemma lower_number (hs : n ≤ S) (h : S ∈ slots D n)
    (hu : c*db n ≤ prob slope (actual n u (S := S))) :
    c * exp (-distortion D) * size n ≤ number n S u := by
  rw [number_exact]
  apply le_trans _ (mul_le_mul hu (inverse_sandwich hs h).1
    (mul_nonneg (entropy_pos n).le (exp_pos _).le) (prob_nonneg slope_bias _))
  exact le_of_eq (by unfold size; ring)

lemma slots_large (hd : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ S ∈ slots D n, n ≤ S ∧ (S:ℝ) ≤ 3*n := by
  filter_upwards [Scale.duration (mul_nonneg hd (log_pos (by norm_num : (1:ℝ)<2)).le)]
    with n h
  exact fun _ hs => h _ (duration_log (in_slots.mp hs))

structure Bounds (D c C u : ℝ) (n : ℕ) : Prop where
  per : ∀ S ∈ slots D n, ∀ v : ℝ, number n S v ≤ C * size n
  lower : c * size n ≤ mass D n u
  upper : mass D n u ≤ C * size n
  lo : c * densityScale n ≤ density D n u
  hi : density D n u ≤ C * densityScale n

theorem band_mass :
    ∃ D₀ u₀ b : ℝ, 0 < D₀ ∧ 0 < u₀ ∧ u₀ ≤ 1/3 ∧ 0 < b ∧
      (∀ᶠ n : ℕ in atTop, ∃ S ∈ slots D₀ n, ∀ u ≤ u₀, b*size n ≤ number n S u) ∧
      ∀ D : ℝ, D₀ ≤ D → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ n : ℕ in atTop, ∀ u ≤ u₀, Bounds D c C u n := by
  obtain ⟨D₀,u₀,a,hD₀,hu₀,hu₁,ha,h⟩ := critical_lower
  let b := a * exp (-distortion D₀)
  have hb : 0 < b := by unfold b; positivity
  have hl : ∀ᶠ n : ℕ in atTop, ∃ S ∈ slots D₀ n, ∀ u ≤ u₀, b*size n ≤ number n S u := by
    filter_upwards [h,slots_large hD₀.le] with n h hn
    obtain ⟨S,hd,hg⟩ := h
    have hs := in_slots.mpr hd
    exact ⟨S,hs,fun _ hv => lower_number (hn S hs).1 hs (hg _ hv)⟩
  refine ⟨D₀,u₀,b,hD₀,hu₀,hu₁,hb,hl,?_⟩
  intro D hd
  have hD := hD₀.trans_le hd
  obtain ⟨g⟩ := gauge_exists (by norm_num : (0:ℝ)<1/4)
  let A := liveC g * exp (g.κ*D) * exp (distortion D)
  let B := (2*D+1)*A
  have hA : 0 < A := by have := liveC_pos g; unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  let l := exp (-(D*log 2))/2
  let v := exp (D*log 2)/2
  have hl' : 0 < l := by unfold l; positivity
  have hv : 0 < v := by unfold v; positivity
  refine ⟨min b (l*b),max A (max B (v*B)),by positivity,by positivity,?_⟩
  filter_upwards [hl,slots_large hD.le,eventually_gt_atTop 0] with n hn hs h₀
  intro u hu
  obtain ⟨S,hS,hm⟩ := hn
  have hp := size_pos n
  have hg (t) (ht : t ∈ slots D n) (w : ℝ) : number n t w ≤ A*size n :=
    upper_number g h₀ (hs t ht).1 ht w
  have h₁ : b*size n ≤ mass D n u := (hm u hu).trans (single_le_sum
    (f := fun t => number n t u) (fun _ _ => number_nn _ _ _) (slots_mono hd n hS))
  have h₂ : mass D n u ≤ B*size n := by
    apply (sum_le_sum (fun t ht => hg t ht u)).trans
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (slots_card hD.le n) hA.le) hp.le
  have h₃ := density_sandwich D n u
  refine ⟨fun t ht w => (hg t ht w).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) hp.le), (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans h₁,
    h₂.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hp.le),?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (densityScale_pos n).le).trans
    apply le_trans _ ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h₁ (by positivity : (0:ℝ)≤3^n)) hl'.le).trans h₃.1)
    exact le_of_eq (by unfold densityScale; ring)
  apply (h₃.2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂
    (by positivity)) hv.le)).trans
  rw [← mul_div_assoc,← mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (densityScale_pos n).le

end Band

end
end Collatz.B2
