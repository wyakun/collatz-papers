module

public import Records.RelativeRate
public import Records.ProtectedLaw

/-! The joint law in a band. The volume is common, the cells may vary arbitrarily with duration, and the bound sums absolute errors before any cancellation. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Rees Starts

variable {p n : ℕ}

def tested (n S : ℕ) (t : ℝ) (cs : List Cut) (o : Sides) (A : Event p) : ℝ :=
  multiplicity (fun x : Bits S => (actual n t x ∧ readEnds A x) ∧ tests o cs n x)

def bare (n S : ℕ) (t : ℝ) (A : Event p) : ℝ :=
  multiplicity (fun x : Bits S => actual n t x ∧ readEnds A x)

def kept (n : ℕ) (D t : ℝ) (cs : ℕ → List Cut) (o : ℕ → Sides) (A : Event p) :=
  ∑ S ∈ slots D n, tested n S t (cs S) (o S) A

def baseCount (n : ℕ) (D t : ℝ) (A : Event p) :=
  ∑ S ∈ slots D n, bare n S t A

def every (p : ℕ) : Event p := fun _ _ _ => True

structure Matched (n p : ℕ) (D t w R : ℝ) (cs : ℕ → List Cut) (o : ℕ → Sides) : Prop where
  pos : 0 < mass D n t
  width : 0 < w
  small : R * err n ≤ 1/2
  bound : ∀ A : Event p,
    ∑ S ∈ slots D n, |tested n S t (cs S) (o S) A - w * bare n S t A| ≤
      R * err n * (w * mass D n t)

theorem band_digits (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) :
    ∃ D₀ u : ℝ, 0 < D₀ ∧ 0 < u ∧ u ≤ 1/3 ∧
      ∀ α K : ℝ, 0 < α → α ≤ 1 → 0 < K →
      ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, D₀ ≤ D → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop, ∀ (cs : ℕ → List Cut) (o : ℕ → Sides) (w t : ℝ),
      1/GapLaw.radius c n ≤ w → (∀ S ∈ slots D n, Windows α K n S (cs S) ∧ volume (cs S) = w) →
      0 ≤ t → t ≤ u →
        Matched n ⌊α*n/4⌋₊ D t w R cs o := by
  obtain ⟨D₀,u,_,hd,hu,hu',_,_,hb⟩ := band_mass
  refine ⟨D₀,u,hd,hu,hu',fun a K ha ha' hK => ?_⟩
  obtain ⟨M,_,c,hc,H⟩ := observed_Aplus lines logs ha ha' hK
  refine ⟨c,hc,fun D hD => ?_⟩
  have hD' := hd.trans_le hD
  obtain ⟨C,hC,H⟩ := H D hD'.le
  obtain ⟨l,_,hl,_,h⟩ := hb D hD
  let R := (2*D+1)*C*8/l
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R,hR,?_⟩
  filter_upwards [H,h,eventually_gt_atTop 0,relative_small hR (by norm_num : (0:ℝ)<1/2)]
    with n H h hn hsmall
  intro cs o w t hw hv ht ht'
  have hw' : 0 < w := (div_pos one_pos (GapLaw.radius_pos _ _)).trans_le hw
  have he := err_nonneg n
  have hp := size_pos n
  refine ⟨(mul_pos hl hp).trans_le (h t ht').lower,hw',hsmall,?_⟩
  intro A
  unfold R
  calc
    _ ≤ ∑ _ ∈ slots D n, C*w*(8*size n*err n) := by
      apply sum_le_sum
      intro S hS
      obtain ⟨h₁,h₂⟩ := hv S hS
      obtain ⟨g,_,hf,hg⟩ := H S _ (in_slots.mp hS) h₁ (by rwa [h₂])
      have hh := hg (o S) t ht _ (reads_both g hf M A)
      dsimp only at hh
      rw [h₂] at hh
      exact hh.trans (by rw [mul_assoc]; exact
        mul_le_mul_of_nonneg_left (transfer_rate hn) (by positivity))
    _ ≤ (2*D+1)*(C*w*(8*size n*err n)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (slots_card hD'.le _) (by positivity)
    _ = (2*D+1)*C*8/l*err n*(w*(l*size n)) := by field_simp
    _ ≤ _ := by gcongr; exact (h t ht').lower

end Band

end
end Collatz.B2
