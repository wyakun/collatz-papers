module

public import Records.Precision

/-! Finite two-term comparison at the critical bias. The set left over
after extracting the early exceptions and the competing paths is kept
explicit, with its tested and untested costs separate. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Finset Classical Filter
open GapLaw (radius)

noncomputable section

variable {l d n g₀ : ℕ} {cs : List Cut} {δ K : ℝ}

def discrepancy (F G E : Bits d → Prop) (w : ℝ) :=
  prob slope (fun z => (¬ (F z ↔ G z)) ∧ E z) + w*prob slope (fun z => ¬ (F z ↔ G z))

lemma remove_event (P B : Bits d → Prop) :
    prob slope P ≤ prob slope B + prob slope (fun z => P z ∧ ¬ B z) := by
  unfold prob
  rw [← E_add]
  apply E_mono slope_bias
  intro z
  by_cases hp : P z <;> by_cases hb : B z <;> simp [hp,hb]

theorem comparison (F G E : Bits d → Prop) {w : ℝ} (hw : 0 ≤ w) :
    |prob slope (fun z => F z ∧ E z) - w * prob slope F| ≤
      |prob slope (fun z => G z ∧ E z) - w * prob slope G| + discrepancy F G E w := by
  have h (R : Bits d → Prop) :
      |prob slope (fun z => F z ∧ R z) - prob slope (fun z => G z ∧ R z)| ≤
        prob slope (fun z => (¬ (F z ↔ G z)) ∧ R z) := by
    rw [abs_le,neg_le, neg_sub]
    constructor <;> rw [prob,prob,prob,← E_sub] <;> apply E_mono slope_bias <;>
      intro z <;> by_cases hf : F z <;> by_cases hg : G z <;> by_cases hr : R z <;>
      simp [hf,hg,hr]
  have h₁ := h E
  have h₂ := mul_le_mul_of_nonneg_left (h (fun _ => True)) hw
  simp only [and_true] at h₂
  rw [← abs_of_nonneg hw,← abs_mul,abs_of_nonneg hw] at h₂
  have h₃ := abs_le.mp (le_refl |prob slope (fun z => G z ∧ E z) - w * prob slope G|)
  unfold discrepancy
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

/-- One common budget for both terms in (V). No invariance requirement
on F, E, or the remainder B. The cover is an inclusion, with no
probabilistic assumption about the number of meetings. -/
theorem selection_linear (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut},
      Spaced δ K n l d cs → 1/radius c n ≤ volume cs →
      ∀ {ι : Type} (S : Finset ι) (σ : ι → Bits l → State)
      (A : Bits l → Prop) (g₀ : ℕ) (F G E B : Bits (l+d) → Prop),
      (∀ z, E z → cell cs n (num z)) →
      (∀ x y, (¬ (F (Fin.append x y) ↔ G (Fin.append x y))) →
        B (Fin.append x y) ∨ (count x + count y = n ∧ covered S σ A n g₀ x y)) →
      discrepancy F G E (volume cs) ≤
        (prob slope (fun z => B z ∧ E z) + volume cs * prob slope B) +
        (prob slope A + S.card * odds^g₀) * (3^cs.length+1) * volume cs := by
  obtain ⟨c,hc,h⟩ := competition_linear lines logs hδ hK
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n h
  intro l d cs fit hw ι S σ A g₀ F G E B he cover
  let P (z : Bits (l+d)) := ¬ (F z ↔ G z)
  have h₁ := remove_event (fun z => P z ∧ E z) (fun z => B z ∧ E z)
  have h₂ := remove_event P B
  have ha := h fit hw S σ A g₀ (fun z => (P z ∧ E z) ∧ ¬ (B z ∧ E z)) (by
    rintro x y ⟨⟨hp,ht⟩,hb⟩
    obtain ⟨hn,hr⟩ := (cover x y hp).resolve_left (fun hB => hb ⟨hB,ht⟩)
    exact ⟨⟨hn,he _ ht⟩,hr⟩)
  have hn : 1/radius c n ≤ volume [] :=
    hw.trans (by simpa [volume] using fit.vol.2)
  have hb := h (Spaced.nil d) hn S σ A g₀ (fun z => P z ∧ ¬ B z) (by
    rintro x y ⟨hp,ht⟩
    obtain ⟨hh,hr⟩ := (cover x y hp).resolve_left ht
    exact ⟨⟨hh,by simp [cell]⟩,hr⟩)
  apply (add_le_add (h₁.trans (add_le_add le_rfl ha))
    (mul_le_mul_of_nonneg_left (h₂.trans (add_le_add le_rfl hb)) fit.vol.1.le)).trans
  simp only [List.length_nil,pow_zero,one_mul,show volume [] = 1 by simp [volume]]
  exact le_of_eq (by ring)

end
end Collatz.B2
