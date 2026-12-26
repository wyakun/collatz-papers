module

public import Records.Uniform
public import Records.Windows

/-! Orbit closure on the original word space. Mixed orbits have a real witness and a failed pointwise test, possibly at different words. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Rees

variable {l d n : ℕ} {cs : List Cut} {J : MatchingAt} {F P : Bits l → Prop}

def Layout.core (g : Layout l cs) (J : MatchingAt) (n : ℕ) (P : Bits l → Prop) (x : Bits l) :=
  g.regular x ∧ count x = n ∧ ∀ y, g.same J x y → P y

def Layout.missed (g : Layout l cs) (J : MatchingAt) (n : ℕ)
    (F P : Bits l → Prop) (x : Bits l) :=
  g.regular x ∧ count x = n ∧ (∃ y, g.same J x y ∧ F y) ∧ ∃ z, g.same J x z ∧ ¬ P z

lemma Layout.core_accept (g : Layout l cs) : g.Accepts J (g.core J n P) := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro x y h ⟨ha,hb,hc⟩
  obtain ⟨he,hf⟩ := g.same_data h
  exact ⟨hf.mp ha,he.symm.trans hb,fun z hz => hc z ((g.same_equiv J).trans h hz)⟩

lemma Layout.missed_accept (g : Layout l cs) : g.Accepts J (g.missed J n F P) := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro x y h ⟨ha,hb,⟨u,hu,hf⟩,⟨v,hv,hp⟩⟩
  obtain ⟨he,hr⟩ := g.same_data h
  have t := g.same_equiv J
  exact ⟨hr.mp ha,he.symm.trans hb,⟨u,t.trans (t.symm h) hu,hf⟩,v,t.trans (t.symm h) hv,hp⟩

lemma Layout.core_self (g : Layout l cs) {x} (hx : g.core J n P x) : P x :=
  hx.2.2 x ((g.same_equiv J).refl x)

lemma Layout.missed_of (g : Layout l cs) {x} (hr : g.regular x)
    (hn : count x = n) (hx : F x) (he : ¬ g.core J n P x) : g.missed J n F P x := by
  refine ⟨hr,hn,⟨x,(g.same_equiv J).refl x,hx⟩,?_⟩
  by_contra! h
  exact he ⟨hr,hn,h⟩

def tests (o : Sides) (cs : List Cut) (n : ℕ) (x : Bits l) :=
  ∀ i ∈ cs, o.test i n (num x)

lemma tests_cell {o : Sides} {x : Bits l} (h : tests o cs n x) : cell cs n (num x) :=
  fun i hi => o.outer i _ (h i hi)

def charge (E : Bits l → Prop) (w : ℝ) (B : Bits l → Prop) :=
  prob slope (fun x => B x ∧ E x) + w * prob slope B

lemma charge_union (E : Bits l → Prop) {w : ℝ} (hw : 0 ≤ w) (A B : Bits l → Prop) :
    charge E w (fun x => A x ∨ B x) ≤ charge E w A + charge E w B := by
  have hu (R : Bits l → Prop) :
      prob slope (fun x => (A x ∨ B x) ∧ R x) ≤
      prob slope (fun x => A x ∧ R x) + prob slope (fun x => B x ∧ R x) := by
    unfold prob
    rw [← E_add]
    apply E_mono slope_bias
    intro x
    by_cases ha : A x <;> by_cases hb : B x <;> simp [ha,hb]
    split <;> norm_num
  have h := hu (fun _ => True)
  simp only [and_true] at h
  unfold charge
  linarith only [hu E,mul_le_mul_of_nonneg_left h hw]

/-- A deterministic split that does not require an event-cover hypothesis. -/
def balance (g : Layout (l+d) cs) (J : MatchingAt) (n b R g₀ : ℕ) (q : ℝ)
    (F P : Bits (l+d) → Prop) (z : Bits (l+d)) :=
  ¬g.regular z ∨ (g.core J n P z ∧ ¬F z ∧ ¬joinPred (competing n b R g₀ q
    (l := l) (d := d)) z)

theorem orbit_cover (g : Layout (l+d) cs) (J : MatchingAt) (b R g₀ : ℕ) (q : ℝ)
    (F P : Bits (l+d) → Prop) (hF : ∀ z, F z → count z = n)
    (x : Bits l) (y : Bits d)
    (h : ¬(F (Fin.append x y) ↔ g.core J n P (Fin.append x y))) :
    (g.missed J n F P (Fin.append x y) ∨ balance g J n b R g₀ q F P (Fin.append x y)) ∨
    (count x + count y = n ∧ competing n b R g₀ q x y) := by
  by_cases hr : g.regular (Fin.append x y)
  · by_cases hf : F (Fin.append x y)
    · exact .inl (.inl (g.missed_of hr (hF _ hf) hf (fun hc => h (iff_of_true hf hc))))
    have hc : g.core J n P (Fin.append x y) := by
      by_contra he
      exact h (iff_of_false hf he)
    by_cases hp : competing n b R g₀ q x y
    · exact .inr ⟨(count_append x y).symm.trans hc.2.1,hp⟩
    exact .inl (.inr (.inr ⟨hc,hf,by simpa only [joinPred_apply]⟩))
  exact .inl (.inr (.inl hr))

end
end Collatz.B2
