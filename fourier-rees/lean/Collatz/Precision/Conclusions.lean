module

public import Collatz.SparseMoment.Main
public import Collatz.Precision.Conditional

/-!
# Residue laws with the two Diophantine inputs displayed

These are the public specializations of the transfer lemmas. In particular
no cancellation bound or probabilistic limit theorem is a premise here.
-/

@[expose] public section

namespace Collatz.Precision.Conclusions

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical
noncomputable section

variable {ε A c : ℝ}
variable (lines : Collatz.Subspace.External.Schlickewei23)
variable (logs : Collatz.Separation.External.BLS)

include lines logs

theorem odd (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ p : ℕ, 0 < p → (p:ℝ) ≤ v*s → ∀ b, b%2 = 1 →
          |((N p:ℝ)/2) * prob hs d (Endpoint s p b) - 1| ≤ C * loss A s :=
  Precision.odd he ha (SparseMoment.band lines logs)

theorem pairs (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p, Fits v s h p → ∀ a b,
          |(K h p:ℝ) * prob hs d (Canonical s h p a b) - 1| ≤ C * loss A s ∧
          (0 < p → b%2 = 1 →
            |((K h p:ℝ)/2) * prob hs d (Actual s h p a b) - 1| ≤ C * loss A s) :=
  Precision.pairs he ha (SparseMoment.band lines logs)

theorem intervals (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p, Fits v s h p → ∀ (a : ℕ) (b : Side) (l : ℝ) (J : ℝ → Prop),
          (∀ z, J z → l ≤ z ∧ z ≤ l+1/N p) →
          ((K h p:ℝ) * prob hs d (Unreduced s h a b J) ≤ 1+C*loss A s) ∧
          (0 ≤ l → l + 1/N p ≤ 1 → (∀ z, l < z → z < l+1/N p → J z) →
            |(K h p:ℝ) * prob hs d (RealTest s h a b J) - 1| ≤ C*loss A s) :=
  Precision.intervals he ha (SparseMoment.band lines logs)

theorem unreduced (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p, Fits v s h p → sigma hs d h p ≤ C*loss A s ∧ ∀ a b,
          |(K h p:ℝ)*prob hs d (Raw s h p a b)-1| ≤ C*loss A s :=
  Precision.unreduced he ha (SparseMoment.band lines logs)

theorem conditional_law (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p, Fits v s h p → 0 < p → ∀ a,
          0 < prob hs d (start s h a) ∧
          ∀ Y ⊆ range (N p), (∀ b ∈ Y, b%2=1) →
            |prob hs d (fun G => start s h a G ∧ target s p Y G) / prob hs d (start s h a) -
              Y.card*(2/(N p:ℝ))| ≤ C*loss A s*(Y.card*(2/(N p:ℝ))) :=
  Precision.conditional_law he ha (SparseMoment.band lines logs)

theorem rees_one (he : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ ∀ (s : ℕ) (hs : 0 < s) (d : Law), d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ v*s → ∀ Y ⊆ range (N p),
        prob hs d (target s p Y) ≤ 4*Y.card/N p ∧
        prob hs d (target s p Y) ≤ 4*s*Y.card/N p :=
  Precision.rees_one he (SparseMoment.band lines logs)

theorem rees_four_one (he : 0 < ε) (hc : 0 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ (s : ℕ) (hs : 0 < s) (d : Law), d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ w*s → ∀ b,
        |prob hs d (DigitTest s p b) - 1/(N p:ℝ)| ≤ c/(N p:ℝ) :=
  Precision.rees_four_one he hc (SparseMoment.band lines logs)

end

end Collatz.Precision.Conclusions
