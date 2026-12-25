module

public import Collatz.Exchange.CompactRecords

/-!
# Choosing one moment order before the width
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

/-- Constants do not see the segment length or the density. -/
def coefficient (A C d : ℝ) (r : ℕ) :=
  ((1+C)/2)^((r:ℝ)-1) * ((σ r)^(-A)*d)

variable {A C d a p γ α : ℝ} {s D h e r b : ℕ}

lemma coefficient_pos (hC : 0 ≤ C) (hd : 0 < d) (A : ℝ) (r : ℕ) :
    0 < coefficient A C d r := by
  have := σ_pos r
  unfold coefficient
  positivity

lemma price_factor (A C d : ℝ) (r s : ℕ) :
    ((1+C)/2)^((r:ℝ)-1)*((σ r*s)^(-A)*d) = coefficient A C d r * GapLaw.loss A s := by
  rw [GapLaw.loss,coefficient,mul_rpow (σ_pos r).le (Nat.cast_nonneg _),
    rpow_neg (Nat.cast_nonneg (α := ℝ) s)]
  ring

lemma large_order (A C : ℝ) (ha : 0 < a) :
    ∃ r : ℕ, 1 ≤ (r:ℝ) ∧ C+C*A ≤ (r:ℝ)-1 ∧ 300*(12+A) ≤ ((r:ℝ)-1)*a := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max 1 (max (C+C*A+1) (300*(12+A)/a+1)))
  rw [max_lt_iff,max_lt_iff] at hr
  exact ⟨r,hr.1.le,by linarith [hr.2.1],
    (div_le_iff₀ ha).mp (by linarith [hr.2.2])⟩

lemma eventually_long (r : ℕ) (D₀ : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ p v : ℝ, ∀ D h e : ℕ, Range p v s r D h e → D₀ ≤ D := by
  have ht : Tendsto (fun s : ℕ => 64 * σ r * (s:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by have := σ_pos r; positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (D₀:ℝ))] with s hs
  intro p v D h e g
  rw [mul_assoc] at hs
  exact_mod_cast hs.trans (g.low.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) D) g.bias.2.le))

def Segments (u γ A : ℝ) (r : ℕ) (L : ℝ) :=
  ∀ᶠ s : ℕ in atTop, ∀ p v : ℝ, p ≤ 1-u → ∀ h e D : ℕ, Range p v s r D h e →
    ∀ b, MomentBound p γ r h e D b (Fourier.band (Precision.cutoff v s)) (L*GapLaw.loss A s)

end

end Collatz.Exchange
