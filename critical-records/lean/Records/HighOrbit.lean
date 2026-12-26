module

public import Records.Plunge

/-! A local first moment on the orbit enlargement. A zero-th visit absorbs the auxiliary initial intercept used by orbit propagation. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Tails
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

open Band (pinned pot)
variable {S n : ℕ} {D R B U y : ℝ} {x : Bits S} {cs : List Cut} {M : MatchingAt}

def cutoff (U : ℝ) := U/(2*log 3)

lemma cut_id (U : ℝ) : log 3*cutoff U = U/2 := by
  have := Band.log3
  unfold cutoff
  field_simp

lemma above_of {x : Bits S} (h : ¬ low (U/2) x) :
    Above slope 1 (cutoff U) x := by
  intro i hi
  have he : -(U/2) ≤ walk x i := le_of_not_gt fun he => h ⟨i,hi,he⟩
  rw [walk_eq,← cut_id] at he
  apply nonneg_of_mul_nonneg_right _ Band.log3
  linarith

lemma flow_shift (x : Bits S) :
    flow (1/8) x S = gain x/8 + flow 0 x S := by
  rw [flow_expansion x le_rfl,flow_expansion (h := 0) x le_rfl,← gain_log,walk_eq,
    mul_comm (log 3),level]
  ring

lemma large_potential (h : ¬ low (U/2) x)
    (hh : exp U < 2*flow (1/8) x S) (hy : level x S ≤ D) :
    exp (U/2) < 4*exp (D*log 3)*pot (cutoff U) (log 3) (Band.interior 0 S) x := by
  let Z := pot (cutoff U) (log 3) (Band.interior 0 S) x
  have hg := gain_pos x
  have hf : flow 0 x S ≤ gain x * exp (U/2)*Z := by
    simpa only [cut_id] using Band.flow_bound (above_of h) (le_refl (log 3))
  have h₀ : 1 ≤ exp (U/2)*Z := by
    have he : exp (-(U/2)) ≤ Z := by
      apply le_trans _ (single_le_sum
        (f := fun j => exp (-log 3*(cutoff U+level x j)))
        (fun _ _ => (exp_pos _).le)
        (show 0 ∈ Band.interior 0 S from mem_filter.mpr
          ⟨mem_range.mpr (by omega),le_rfl,Nat.zero_le _⟩))
      simp [level,neg_mul,cut_id]
    apply le_trans _ (mul_le_mul_of_nonneg_left he (exp_pos (U/2)).le)
    rw [← exp_add,add_neg_cancel,exp_zero]
  rw [flow_shift] at hh
  have hg' : gain x ≤ exp (D*log 3) := by
    rw [← gain_log,walk_eq,exp_le_exp]
    exact mul_le_mul_of_nonneg_right hy Band.log3.le
  apply (mul_lt_mul_iff_right₀ (exp_pos (U/2))).mp
  rw [← exp_add,add_halves]
  have hp : 0 ≤ Z := Band.pot_nn _ _ _ _
  change exp U < exp (U/2)*(4*exp (D*log 3)*Z)
  linarith only [hh,hf,mul_le_mul_of_nonneg_left h₀ hg.le,hg,
    mul_le_mul_of_nonneg_right hg' (mul_nonneg (exp_pos (U/2)).le hp)]

def high (g : Layout S cs) (M : MatchingAt) (n : ℕ) (U : ℝ) :=
  otherMiss g M n 0 (U/2) (fun z => flow 0 z S ≤ exp U)

lemma high_properties {g : Layout S cs} (hm : Valid M)
    (hd : |n*log 3-S*log 2| ≤ D) (h : high g M n U x) :
    pinned (cutoff U) (n-S*slope) x ∧
    exp (U/2) < 4*exp D * pot (cutoff U) (log 3) (Band.interior 0 S) x := by
  have hb := h.2 x ((g.same_equiv M).refl x)
  obtain ⟨z,hz,hf⟩ := h.1.2.2.2
  have he := (g.same_data hz).1
  have ht := (g.moves hm ((g.same_equiv M).symm hz)).flow_complete le_rfl
    (show ones z S = ones x S from he.symm)
  have hh : level x S ≤ D/log 3 := by
    rw [level_last,h.1.2.1,le_div_iff₀ Band.log3,sub_mul,mul_assoc,
      show Rates.slope*log 3 = log 2 from div_mul_cancel₀ _ Band.log3.ne']
    exact (abs_le.mp hd).2
  have h' := large_potential hb ((lt_of_not_ge hf).trans_le ht) hh
  rw [div_mul_cancel₀ _ Band.log3.ne'] at h'
  exact ⟨⟨above_of hb,by rw [level_last,h.1.2.1]⟩,h'⟩

def momentC (D : ℝ) :=
  4*exp D * (Band.visitC (log 3)*(D/log 3+1)*(2+1/(log 3/4))^2*(16*Band.remainder 0))

lemma moment_nn (hd : 0 ≤ D) : 0 ≤ momentC D := by
  have := Band.log3
  have hv := Band.visitC_pos Band.log3
  have hr := Band.remainder_nn 0
  unfold momentC
  positivity

lemma cut_growth (hu : 0 ≤ U) (hd : 0 ≤ D) (hy : y ≤ D/log 3)
    (hb : 0 ≤ cutoff U+y) :
    (cutoff U+1)*(cutoff U+y+2) ≤
    (D/log 3+1)*(2+1/(log 3/4))^2*exp (U/4) := by
  have h₃ := Band.log3
  have hr : 0 ≤ cutoff U := by unfold cutoff; positivity
  have hx := exp_linear (by positivity : 0 < log 3/4) hr
  have h₀ : cutoff U+y+2 ≤ (D/log 3+1)*(cutoff U+2) := by
    linarith only [hy,div_nonneg hd h₃.le,mul_nonneg (div_nonneg hd h₃.le) hr]
  apply le_trans (mul_le_mul ((show cutoff U+1 ≤ cutoff U+2 by linarith).trans hx)
    (h₀.trans (mul_le_mul_of_nonneg_left hx (by positivity))) (by linarith) (by positivity))
  have he : exp (log 3/4*cutoff U)*exp (log 3/4*cutoff U) = exp (U/4) := by
    rw [← exp_add]; congr 1; linarith only [cut_id U]
  rw [← he]
  exact le_of_eq (by ring)

lemma high_bound {g : Layout S cs} (hm : Valid M) (hu : 0 ≤ U)
    (hD : 0 ≤ D) (hd : |n*log 3-S*log 2| ≤ D) :
    prob slope (high g M n U) ≤ momentC D * db S * exp (-(1/4)*U) := by
  have hp := decay_pos S
  have h₃ := Band.log3
  have hc := moment_nn hD
  by_cases hex : ∃ x, high g M n U x
  · obtain ⟨x,hx⟩ := hex
    let y := (n:ℝ)-S*slope
    have hh := (high_properties hm hd hx).1
    have hb : 0 ≤ cutoff U+y := by rw [← show level x S=y from hh.2]; exact hh.1 _ le_rfl
    have hy : y ≤ D/log 3 := by
      unfold y
      rw [le_div_iff₀ Band.log3,sub_mul,mul_assoc,
        show Rates.slope*log 3 = log 2 from div_mul_cancel₀ _ Band.log3.ne']
      exact (abs_le.mp hd).2
    have hr : 0 ≤ cutoff U := by unfold cutoff; positivity
    have he : exp (U/2) * prob slope (high g M n U) ≤
        4*exp D*(Band.visitC (log 3)*(cutoff U+1)*(cutoff U+y+2)*
          (16*Band.remainder 0*db S)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (Band.pot_cost hr hb h₃ 0 S) (by positivity))
      rw [prob,← E_mul,← E_mul]
      apply E_mono slope_bias
      intro z
      by_cases hz : high g M n U z
      · obtain ⟨h₁,h₂⟩ := high_properties hm hd hz
        rw [ite_eq_left hz,mul_one,ite_eq_left h₁]
        exact h₂.le
      rw [ite_eq_right hz,mul_zero]
      split
      · exact mul_nonneg (by positivity) (Band.pot_nn _ _ _ _)
      simp
    apply (mul_le_mul_iff_right₀ (exp_pos (U/2))).mp
    apply he.trans
    have ht := Band.visitC_pos h₃
    have hh' := Band.remainder_nn 0
    have hl := mul_le_mul_of_nonneg_left (cut_growth hu hD hy hb)
      (show 0 ≤ 4*exp D*Band.visitC (log 3)*16*Band.remainder 0*db S by positivity)
    rw [mul_left_comm (exp (U/2)),← exp_add,show U/2 + -(1/4)*U=U/4 by ring]
    unfold momentC
    linarith only [hl]
  rw [prob_empty _ (not_exists.mp hex)]
  positivity

def inflated (g : Layout S cs) (M : MatchingAt) (n : ℕ) (U : ℝ) :=
  g.missed M n (actual n 0) (fun x => flow 0 x S ≤ exp U)

theorem inflated_bound :
    ∃ η : ℝ, 0 < η ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ {S n : ℕ} {cs : List Cut} (g : Layout S cs) {M : MatchingAt} {U : ℝ},
      Valid M → 0 < n → |n*log 3-S*log 2| ≤ D → 0 ≤ U →
      prob slope (inflated g M n U) ≤ C * db S * exp (-η*U) := by
  obtain ⟨κ,hκ,h⟩ := global_bound
  let η := min (κ/2) (1/4)
  refine ⟨η,by unfold η; positivity,?_⟩
  intro D hD
  obtain ⟨C,hc,hh⟩ := h D hD
  refine ⟨C+momentC D,add_pos_of_pos_of_nonneg hc (moment_nn hD),?_⟩
  intro S n cs g M U hm hn hd hu
  have hp := decay_pos S
  apply (missed_split g M n 0 (U/2) _).trans
  apply (add_le_add (hh g M 0 _ hm hn hd) (high_bound hm hu hD hd)).trans
  rw [add_mul,add_mul,mul_right_comm C]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right (show η ≤ κ/2 from min_le_left _ _) hu]))
      (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right (show η ≤ 1/4 from min_le_right _ _) hu]))
    (mul_nonneg (moment_nn hD) hp.le)

end Tails

end
end Collatz.B2
