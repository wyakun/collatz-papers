module

public import Records.Settle
public import Records.Reduction

/-! The same comparison controls every additional invariant event, including those on the two reserves. There is no division by the mass of that event. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {S n : ℕ} {cs : List Cut} {M : MatchingAt} {w P V : ℝ}

def Layout.observes (g : Layout S cs) (M : MatchingAt) (A : Bits S → Prop) :=
  ∀ x y, g.same M x y → A x → A y

lemma Layout.intersect (g : Layout S cs) {A G : Bits S → Prop}
    (h : g.Accepts M G) (ha : g.observes M A) :
    g.Accepts M (fun x => G x ∧ A x) :=
  ⟨fun _ hx => h.1 _ hx.1,fun _ _ hxy hx => ⟨h.2 _ _ hxy hx.1,ha _ _ hxy hx.2⟩⟩

lemma intersect_cost (F G E A : Bits S → Prop) (hw : 0 ≤ w) :
    discrepancy (fun x => F x ∧ A x) (fun x => G x ∧ A x) E w ≤ discrepancy F G E w := by
  have hi (x) (h : ¬ (F x ∧ A x ↔ G x ∧ A x)) : ¬ (F x ↔ G x) :=
    fun hh => h (and_congr_left (fun _ => hh))
  exact add_le_add (prob_mono slope_bias fun x hx => ⟨hi _ hx.1,hx.2⟩)
    (mul_le_mul_of_nonneg_left (prob_mono slope_bias hi) hw)

lemma observed_comparison (g : Layout S cs) {F G E : Bits S → Prop}
    (hw : 0 ≤ w) (h : g.Accepts M G) (hn : ∀ x, G x → count x = n)
    (hp : discrepancy F G E w ≤ P)
    (hv : ∀ Q, g.Accepts M Q → (∀ x, Q x → count x=n) →
      |prob slope (fun x => Q x ∧ E x) - w*prob slope Q| ≤ V) :
    ∀ A, g.observes M A →
      |prob slope (fun x => (F x ∧ A x) ∧ E x) -
        w*prob slope (fun x => F x ∧ A x)| ≤ V + P := by
  intro A ha
  exact (comparison _ (fun x => G x ∧ A x) _ hw).trans
    (add_le_add (hv _ (g.intersect h ha) (fun _ hx => hn _ hx.1))
      ((intersect_cost F G E A hw).trans hp))

end
end Collatz.B2
