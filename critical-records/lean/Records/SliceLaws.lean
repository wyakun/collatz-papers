module

public import Records.TileCuts

/-! A common precision and error scale for the exact record and its high-intercept part. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {A : Request} {D α c C δ H t : ℝ} {S n p b j : ℕ}

def selectedCount (cs : List Cut) (n : ℕ) (P : Bits S → Prop) : ℝ :=
  multiplicity (fun x => P x ∧ tests half cs n x)

def highRecord (n : ℕ) (t H : ℝ) (w : Bits S) := actual n t w ∧ H < flow 0 w S

structure Laws (α D c C δ : ℝ) (n : ℕ) : Prop where
  size : ∀ S ∈ Band.slots D n, n ≤ S ∧ (S:ℝ) ≤ 3*n
  per : ∀ S ∈ Band.slots D n, ∀ t : ℝ, Band.number n S t ≤ C*Band.size n
  tested : ∀ S ∈ Band.slots D n, ∀ cs : List Cut, Windows α 4 n S cs →
    fee c n ≤ volume cs → ∀ t : ℝ, 0 ≤ t →
    |selectedCount (S := S) cs n (actual n t) - volume cs*Band.number n S t| ≤
      C*volume cs*Band.size n*err n
  tail : ∀ S ∈ Band.slots D n, ∀ cs : List Cut, Windows α 4 n S cs →
    fee c n ≤ volume cs → ∀ t H : ℝ, 0 ≤ t → 1 ≤ H →
    selectedCount (S := S) cs n (highRecord n t H) ≤ C*volume cs*Band.size n*H^(-δ)

lemma subcount {P Q : Bits S → Prop} (h : ∀ x, P x → Q x) :
    (multiplicity P:ℝ) ≤ multiplicity Q := by
  unfold multiplicity
  norm_cast
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩

theorem laws (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (ha : 0 < α) (hu : α ≤ 1) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Laws α D c C δ n := by
  obtain ⟨b,hb,h⟩ := count_Aplus lines logs ha hu (by norm_num : (0:ℝ)<4)
  obtain ⟨d,δ,hd,hδ,h'⟩ := Tails.intercept_tail lines logs ha hu (by norm_num : (0:ℝ)<4)
  obtain ⟨g⟩ := gauge_exists (by norm_num : (0:ℝ)<1/4)
  refine ⟨min b d,δ,lt_min hb hd,hδ,?_⟩
  intro D hD
  obtain ⟨V,hV,h⟩ := h D hD
  obtain ⟨T,hT,h'⟩ := h' D hD
  let U := Band.liveC g * exp (g.κ*D) * exp (Band.distortion D)
  have hU : 0 < U := by have := Band.liveC_pos g; unfold U; positivity
  let C := max U (max (8*V) T)
  refine ⟨C,lt_of_lt_of_le hU (le_max_left _ _),?_⟩
  filter_upwards [h,h',Band.slots_large hD,eventually_gt_atTop 0] with n hh ht hs hn
  have hp := Band.size_pos n
  have he := err_nonneg n
  have hv (cs : List Cut) (hw : fee (min b d) n ≤ volume cs) :=
    (fee_pos _ _).trans_le hw
  refine ⟨hs,?_,?_,?_⟩
  · intro S hS t
    exact (Band.upper_number g hn (hs _ hS).1 hS t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
  · intro S hS cs hw hf t h₀
    have hw' := hv cs hf
    apply (hh S cs (Band.in_slots.mp hS) hw (lower_precision (min_le_left _ _) hf)
      half t h₀).trans
    have hl : 8*V ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    change V*volume cs*Band.entropyScale n*Scale.rateV n ≤ _
    rw [mul_assoc (V * _)]
    apply (mul_le_mul_of_nonneg_left (transfer_rate hn) (by positivity : 0 ≤ V*volume cs)).trans
    linarith only [mul_le_mul_of_nonneg_right hl
      (show 0 ≤ volume cs*Band.size n*err n by positivity)]
  intro S hS cs hw hf t H h₀ hH
  have hw' := hv cs hf
  have hx : 0 < H := one_pos.trans_le hH
  apply le_trans _ ((ht S hS cs hw (lower_precision (min_le_right _ _) hf)
    half H hH).trans _)
  · apply subcount
    rintro x ⟨⟨ha',hu'⟩,hs'⟩
    exact ⟨Band.shrink_actual ha' h₀,hs',hu'⟩
  have hu' : T ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  gcongr

end Starts

end
end Collatz.B2
