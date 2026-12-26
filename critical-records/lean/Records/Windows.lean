module

public import Records.Residual

/-! From the article's clipped, separated cuts to the successive terminal
segments. The first gap may pay for any past of length at most αn/2.
Only the final cut may extend beyond the input length. -/

@[expose] public section

namespace Collatz.B2

open Filter Rates Rees Classical
open GapLaw (radius)

noncomputable section

variable {α K : ℝ} {n S l d : ℕ} {cs : List Cut}

/-- The list is ordered from the latest cut to the earliest one. -/
def Windows (α K : ℝ) (n S : ℕ) (cs : List Cut) :=
  (∀ i ∈ cs, α*n ≤ (min i.b S : ℕ) ∧ (i.b:ℝ) ≤ K*n ∧ (i.h:ℝ) ≤ K*n ∧
      0 < i.width ∧ i.width ≤ 1) ∧
  cs.Pairwise (fun i j => ((min j.b S : ℕ):ℝ) + α*n ≤ (min i.b S : ℕ))

def finish (l S : ℕ) : List Cut → ℕ
  | [] => l
  | i::_ => min i.b S

lemma Windows.earlier (hα : 0 < α) (hn : 0 < n) (h : Windows α K n S cs)
    (hl : (l:ℝ) ≤ α*n/2) :
    l ≤ finish l S cs ∧ Spaced (α/2) K n l (finish l S cs-l) cs := by
  have hp : 0 < α*n := by positivity
  induction cs with
  | nil => exact ⟨le_rfl,.nil _⟩
  | cons i cs ih =>
    obtain ⟨hi,hw⟩ := h
    obtain ⟨hf,hb,hh,hp₁,hp₂⟩ := hi i (by simp)
    obtain ⟨he,ht⟩ := List.pairwise_cons.mp hw
    have hr : Windows α K n S cs := ⟨fun j hj => hi j (List.mem_cons_of_mem i hj),ht⟩
    obtain ⟨hm,hs⟩ := ih hr
    have gap : ((finish l S cs):ℝ) + α/2*n ≤ (min i.b S : ℕ) := by
      cases cs with
      | nil => rw [finish]; linarith only [hl,hf]
      | cons j js =>
        rw [finish]
        linarith only [he j (by simp),hp]
    have hm' : finish l S cs ≤ min i.b S := by
      exact_mod_cast (show ((finish l S cs):ℝ) ≤ (min i.b S : ℕ) by linarith only [gap,hp])
    have old : ∀ j ∈ cs, j.b ≤ l+(finish l S cs-l) := by
      intro j hj
      rw [Nat.add_sub_of_le hm]
      have hl' : min j.b S < min i.b S := by
        exact_mod_cast (show ((min j.b S : ℕ):ℝ) < (min i.b S : ℕ) by linarith only [he j hj,hp])
      have hsmall : j.b ≤ S := by omega
      cases cs with
      | nil => simp at hj
      | cons k ks =>
        rw [finish]
        rcases List.mem_cons.mp hj with rfl|hj
        · omega
        have hk := (List.pairwise_cons.mp ht).1 j hj
        have : min j.b S ≤ min k.b S := by
          exact_mod_cast (show ((min j.b S : ℕ):ℝ) ≤ (min k.b S : ℕ) by linarith only [hk,hp])
        omega
    rw [finish]
    refine ⟨hm.trans hm',?_⟩
    rw [show min i.b S-l=(finish l S cs-l)+(min i.b S-finish l S cs) by omega]
    apply Spaced.step (p := i.b-min i.b S) hs old (by omega) _ hb hh hp₁ hp₂
    rw [Nat.cast_sub hm']
    linarith only [gap]

theorem Windows.spaced (hα : 0 < α) (hn : 0 < n) (h : Windows α K n (l+d) cs)
    (hl : (l:ℝ) ≤ α*n/2) :
    Spaced (α/2) K n l d cs := by
  cases cs with
  | nil => exact .nil _
  | cons i cs =>
    obtain ⟨hm,hs⟩ := Windows.earlier hα hn h hl
    rw [finish] at hm hs
    by_cases hi : i.b ≤ l+d
    · rw [min_eq_left hi] at hs hm
      have ht : ∀ j ∈ i::cs, j.b ≤ l+(i.b-l) := by
        intro j hj
        rw [Nat.add_sub_of_le hm]
        rcases List.mem_cons.mp hj with rfl|hj
        · exact le_rfl
        have he := (List.pairwise_cons.mp h.2).1 j hj
        have hp : 0 < α*n := by positivity
        have : min j.b (l+d) < min i.b (l+d) := by
          exact_mod_cast (show ((min j.b (l+d) : ℕ):ℝ) < (min i.b (l+d) : ℕ) by
            linarith only [he,hp])
        omega
      have h' := Spaced.tail (t := l+d-i.b) hs ht
      rwa [show i.b-l+(l+d-i.b) = d by omega] at h'
    rw [min_eq_right (by omega),Nat.add_sub_cancel_left] at hs
    exact hs

/-- The comparison bound under the clipped spacing of the article,
including a possible unrestricted string beyond the last window. -/
theorem residual_windows (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hα : 0 < α) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut},
      (l:ℝ) ≤ α*n/2 → Windows α K n (l+d) cs → 1/radius c n ≤ volume cs →
      ∀ (J R g₀ : ℕ) (q : ℝ) (F G E B : Bits (l+d) → Prop),
      (∀ z, E z → cell cs n (num z)) →
      (∀ x y, (¬ (F (Fin.append x y) ↔ G (Fin.append x y))) →
        B (Fin.append x y) ∨ (count x + count y = n ∧ competing n J R g₀ q x y)) →
      discrepancy F G E (volume cs) ≤
        (prob slope (fun z => B z ∧ E z) + volume cs * prob slope B) +
        (candidates l J R).card * (driftPrice J g₀ q + odds^g₀) *
          (3^cs.length+1) * volume cs := by
  obtain ⟨c,hc,h⟩ := residual_linear lines logs (show 0 < α/2 by positivity) hK
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n h hn
  intro l d cs hl hw
  exact h (hw.spaced hα hn hl)

end
end Collatz.B2
