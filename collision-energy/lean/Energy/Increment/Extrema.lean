module

public import Energy.Increment.Curve

@[expose] public section

/-! Uniform comparison of the perturbed extrema. Only the width of
the smoothed staircase depends on the source level. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real Finset
noncomputable section

lemma widths {g : ℕ → ℝ} (hg : Rapid g) :
    ∃ δ : ℕ → ℝ, Rapid δ ∧ (∀ k, 0 < δ k ∧ δ k ≤ 1) ∧
      Rapid (fun k => (3/δ k)*(factor*scale k)*|g k| + 2*δ k) := by
  let w (k : ℕ) := |g k| + (1/2:ℝ)^k
  have hw : Rapid w := (hg.of_le (f := fun k => |g k|) (fun _ =>
    le_of_eq (abs_abs _))).add ((Fast.geom (by norm_num : (0:ℝ)<1/2)
      (by norm_num)).rapid (fun _ => by positivity))
  have hw' (k : ℕ) : 0 < w k := by unfold w;positivity
  let r (k : ℕ) := √(w k)
  have hr (k : ℕ) : 0 < r k := sqrt_pos.mpr (hw' k)
  have he : Rapid r := by
    intro j
    obtain ⟨C,hC,h⟩ := hw (j*2)
    refine ⟨√C,sqrt_nonneg _,fun k => ?_⟩
    rw [abs_of_pos (hr k)]
    apply le_sqrt_of_sq_le
    rw [mul_pow,show r k ^ 2 = w k from sq_sqrt (hw' k).le,← pow_mul]
    simpa only [abs_of_pos (hw' k)] using h k
  obtain ⟨A,hA,ha⟩ := he 0
  have hl (k : ℕ) : r k ≤ A := by simpa only [pow_zero,mul_one,abs_of_pos (hr k)] using ha k
  have hA' := (hr 0).trans_le (hl 0)
  let δ (k : ℕ) := A⁻¹*r k
  have hd (k : ℕ) : 0 < δ k ∧ δ k ≤ 1 :=
    ⟨mul_pos (inv_pos.mpr hA') (hr k),by
      rw [show δ k = A⁻¹*r k by rfl,inv_mul_eq_div]
      exact (div_le_one hA').mpr (hl k)⟩
  have hd' : Rapid δ := he.mul_left _
  refine ⟨δ,hd',hd,?_⟩
  apply Rapid.add _ (hd'.mul_left 2)
  intro j
  obtain ⟨C,hC,h⟩ := he (j+1)
  have hf := factor_pos
  refine ⟨3*A*factor*C,by positivity,fun k => ?_⟩
  have ht := (hd k).1
  have hs := scale_pos k
  have hu : (3/δ k)*(factor*scale k)*|g k| ≤ 3*A*factor*r k*scale k := by
    have hv : |g k| ≤ r k^2 := by
      rw [show r k ^ 2 = w k from sq_sqrt (hw' k).le]
      exact le_add_of_nonneg_right (by positivity)
    apply (mul_le_mul_of_nonneg_left hv (by positivity :
        0 ≤ 3/δ k*(factor*scale k))).trans_eq
    have hp := hr k
    unfold δ
    field_simp
  rw [abs_of_nonneg (by positivity : 0 ≤ 3/δ k*(factor*scale k)*|g k|)]
  apply (mul_le_mul_of_nonneg_right hu (by positivity)).trans
  rw [mul_assoc _ (scale k),← pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [abs_of_pos (hr k)] using h k) (by positivity)

def Transfer (e : ℕ → ℝ) (p : ℕ → Row) :=
  ∀ k : ℕ, ∀ s t, |s| = 1 → safe (k+1) t →
    (∀ u, ∃ v, curve p (k+1) s t u ≤ curve p k s t v + e k) ∧
    (∀ u, ∃ v, curve p k s t u ≤ curve p (k+1) s t v + e k)

lemma transfers (hm : Mixing) (hP : PairMoment) :
    ∃ e : ℕ → ℝ, Rapid e ∧ (∀ k, 0 ≤ e k) ∧ ∀ p, Family p → Transfer e p := by
  obtain ⟨K,hK⟩ := uniform hm hP
  obtain ⟨δ,_,hδ,he⟩ := widths (budget_rapid hm hP K)
  refine ⟨_,he,fun k => ?_,fun p hp k s t hs ht => ?_⟩
  · have hd := (hδ k).1
    have hf := factor_pos
    have hh := scale_pos k
    positivity
  have hl := safe_down ht k.le_succ
  obtain ⟨hd,hu⟩ := hδ k
  have ha := smooth_change hm hP hK hp hs hl hd hu
  exact ⟨curve_compare hp hs ht hl hd hu ha,
    curve_compare hp hs hl ht hd hu (fun u => by rw [abs_sub_comm]; exact ha u)⟩

lemma move_extremum {e : ℕ → ℝ} {p : ℕ → Row} (hp : Family p) (h : Transfer e p)
    (k : ℕ) {s : ℝ} (hs : |s| = 1) : |extremum p (k+1) s - extremum p k s| ≤ e k := by
  have he := h k s 0 hs (by simp [safe])
  simp only [curve,zero_mul,add_zero] at he
  have hu : extremum p (k+1) s ≤ extremum p k s + e k := by
    apply extremum_le
    intro u
    obtain ⟨v,hv⟩ := he.1 u
    linarith only [hv,extremum_ge hp k s v]
  have hl : extremum p k s ≤ extremum p (k+1) s + e k := by
    apply extremum_le
    intro u
    obtain ⟨v,hv⟩ := he.2 u
    linarith only [hv,extremum_ge hp (k+1) s v]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma side_extremum {p : ℕ → Row} (hp : Family p) (k : ℕ) {s : ℝ} (hs : |s| = 1)
    (z : ℝ) : s*(corr z/2)+pdf z*extremum p k s ≤ sidePeak p k s := by
  have hu : extremum p k s ≤ (sidePeak p k s - s*(corr z/2))/pdf z := by
    apply extremum_le
    intro u
    rw [le_div_iff₀ (pdf_pos _)]
    have hh := (sidePeak_bounds hp k hs u z).2
    unfold profileAt lead at hh
    linarith
  rw [le_div_iff₀ (pdf_pos _)] at hu
  linarith

lemma peak_control (hm : Mixing) (hP : PairMoment) :
    ∃ e : ℕ → ℝ, Rapid e ∧ ∀ p, Family p → ∀ s, |s| = 1 → ∀ k,
      |sidePeak p (k+1) s-sidePeak p k s| ≤ e k := by
  obtain ⟨e,he,he',h⟩ := transfers hm hP
  obtain ⟨C,hC,hc⟩ := pdf_decay.bound
  refine ⟨fun k => C*e k,he.mul_left C,fun p hp s hs k => ?_⟩
  have haux (j l : ℕ) (hu : extremum p j s ≤ extremum p l s + e k) :
      sidePeak p j s ≤ sidePeak p l s + C*e k := by
    apply sidePeak_le (add_nonneg (sidePeak_bounds hp l hs 0 0).1 (mul_nonneg hC (he' k)))
    intro u z
    have hh := mul_le_mul_of_nonneg_left ((extremum_ge hp j s u).trans hu) (pdf_pos z).le
    have hy := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hc z)) (he' k)
    unfold profileAt lead
    linarith only [hh,hy,side_extremum hp l hs z]
  have ht := abs_le.mp (move_extremum hp (h p hp) k hs)
  have hl := haux k (k+1) (by linarith [ht.1])
  have hr := haux (k+1) k (by linarith [ht.2])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end Energy.Increment.Grid
