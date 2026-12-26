module

public import Records.Synthesis
public import Records.ListCounts

/-! The translated integer law with its main term written as a sum over gap lists, and the two orbit probabilities in the normalization of the paper. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open IntegerWindow

variable {A : Request} {P : Finset ℕ} {m n : ℕ} {D t z R δ : ℝ}

/-- The main term in (I+), including the stopping bit at the end of a word. -/
def mainTerm (A : Request) (D t : ℝ) (n m : ℕ) :=
  A.Y * (∑ S ∈ Band.slots D n,
    ((Gaps.lists n S t (fun _ => True)).card:ℝ) / 2^(S+1)) /
    (3^A.h * 2^(width A.ds + m))

lemma mainTerm_eq (hn : 0 < n) (A : Request) (D t : ℝ) (m : ℕ) :
    mainTerm A D t n m = (A.Y/A.price 0*Band.density D n t)/N m := by
  simp only [mainTerm,Gaps.list_number hn,Request.price,Band.density,K,M,N,
    pow_zero,mul_one,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  ring

lemma err_article (hn : 0 < n) :
    err n ≤ log ((n:ℝ)+2)^5 / √(n:ℝ) := by
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have ht := log_le_log (by positivity : (0:ℝ) < n) (le_add_of_nonneg_right
    (show (0:ℝ) ≤ 2 by norm_num))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hl ht 5) (sqrt_nonneg _)

lemma Law.full_string (h : Law P n m z R δ) (hn : 0 < n) (w : Bits m) :
    (portion P n w).Nonempty ∧
    |((portion P n w).card:ℝ)/(z/N m) - 1| ≤ R * (log ((n:ℝ)+2)^5 / √(n:ℝ)) ∧
    ∀ H : ℝ, 1 ≤ H →
      ((above (portion P n w) n H).card:ℝ)/(portion P n w).card ≤ 2*R*H^(-δ) := by
  have hz := h.pos
  have hN := N_real m
  have hp : 0 < ((portion P n w).card:ℝ) := by
    have hh := lt_of_lt_of_le (by positivity : (0:ℝ) < 2*z/3) (h.compare le_rfl w).1
    exact pos_of_mul_pos_right hh hN.le
  refine ⟨card_pos.mp (by exact_mod_cast hp),?_,fun H hH =>
    (div_le_iff₀ hp).mpr (h.conditional le_rfl w hH)⟩
  rw [show ((portion P n w).card:ℝ)/(z/N m) - 1 =
      ((N m:ℝ)*(portion P n w).card-z)/z by field_simp,abs_div,abs_of_pos hz]
  apply le_trans _ (mul_le_mul_of_nonneg_left (err_article hn) h.const.le)
  rw [div_le_iff₀ hz,mul_right_comm R (err n)]
  exact h.approx m le_rfl w

/-- A single choice of band, margin and precision for the translated count,
the conditional intercept bound, the remaining lifetime and descent. -/
theorem translated (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) :
    ∃ D₀ u : ℝ, 0 < D₀ ∧ 0 < u ∧ u ≤ 1/3 ∧ MassStatement D₀ u ∧
    ReserveStatement D₀ u ∧ EnergyStatement D₀ u ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ v δ : ℝ, 0 < v ∧ 0 < δ ∧
    ∀ D ≥ D₀, ∃ R : ℝ, 0 < R ∧
    ∀ᶠ n : ℕ in atTop, ∀ (A : Request) (m : ℕ) (t : ℝ),
      A.Valid α D n → A.need n (m+1) ≤ v*n → 0 ≤ t → t ≤ u →
      let P := sample A D n t
      2^m ≤ P.card ∧ 0 < mainTerm A D t n m ∧
      (∀ w : Bits m, (portion P n w).Nonempty ∧
        |((portion P n w).card:ℝ)/mainTerm A D t n m - 1| ≤ R*(log ((n:ℝ)+2)^5/√(n:ℝ)) ∧
        ∀ H : ℝ, 1 ≤ H →
          ((above (portion P n w) n H).card:ℝ)/(portion P n w).card ≤ 2*R*H^(-δ)) ∧
      (0 < lifeRate δ ∧ ∀ k : ℕ, 0 < k →
        later P n k = remain P n k ∧
        ((later P n k).card:ℝ)/P.card ≤ lifeC R*exp (-lifeRate δ*(min k (m+1):ℕ))) ∧
      ∀ η σ : ℝ, 0 < η → 2*(log 3/log 2+η-1) < σ → σ ≤ 2 →
        0 < bitRate σ η δ ∧ ∀ J k : ℕ, 0 < J → σ*k ≤ m →
          ((failures P η n J k).card:ℝ)/P.card ≤
            downC D R*series (bitRate σ η δ)*exp (-bitRate σ η δ*J) := by
  obtain ⟨D₀,u,hd,hu,hu',mass,h,reserve,energy⟩ := records lines logs
  refine ⟨D₀,u,hd,hu,hu',mass,reserve,energy,?_⟩
  intro α hα hα'
  obtain ⟨v,δ,hv,hδ,H⟩ := h α hα hα'
  refine ⟨v,δ,hv,hδ,?_⟩
  intro D hD
  obtain ⟨R,hR,H⟩ := H D hD
  refine ⟨R,hR,?_⟩
  filter_upwards [H,eventually_gt_atTop 0] with n h hn
  intro A m t ha hb ht ht'
  obtain ⟨law,orbit⟩ := (h m t ht ht').1 A ha hb
  have hp : 0 < ((sample A D n t).card:ℝ) := by exact_mod_cast card_pos.mpr orbit.nonempty
  dsimp only
  rw [mainTerm_eq hn]
  refine ⟨law.card_lower,div_pos law.pos (N_real _),law.full_string hn,
    ⟨lifeRate_pos hδ,fun k hk => ⟨later_eq _ _ hk,(div_le_iff₀ hp).mpr
      (orbit.lifetime hk)⟩⟩,?_⟩
  intro η σ he hg hs
  exact ⟨bitRate_pos hδ he hg hs,fun J k hJ hk =>
    (div_le_iff₀ hp).mpr (orbit.descent_bits η σ he hg hs J k hJ hk)⟩

end Starts

end
end Collatz.B2
