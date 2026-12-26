module

public import Records.Fair
public import Collatz.Exchange.Deviation

/-! Fast returns to the odd integers force too many ones in a deterministic prefix of free bits. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {P : Finset ℕ} {n m k j X : ℕ} {R z δ t H : ℝ}
variable {D a b η : ℝ}

def tilt (b : ℝ) := (2-b)/16
def fastRate (b : ℝ) := 2*tilt b^2

lemma fastRate_pos (hb : b < 2) : 0 < fastRate b := by
  have := sub_pos.mpr hb
  unfold fastRate tilt; positivity

lemma excess {l : ℕ} (hj : 0 < j) (h₀ : 0 ≤ b) (hb : b < 2) (hl : (l:ℝ) ≤ b*j) :
    prob (1/2) (fun w : Bits l => j ≤ Rates.count w) ≤ 2*exp (-fastRate b*j) := by
  have ht : 0 < tilt b := by unfold tilt; linarith
  have hs : 1/2 * (l:ℝ) ≤ j := by nlinarith
  rw [fastRate,← neg_mul]
  apply le_trans _ (alarm_mean fair_bias (le_refl l) hs ht (by unfold tilt; linarith))
  apply E_mono fair_bias
  intro w
  split
  · rename_i hw
    apply alarm_bad ht
    intro hq
    have hm := (abs_le.mp hq).2
    have hw' : (j:ℝ) ≤ Rates.count w := by exact_mod_cast hw
    change (j:ℝ) ≤ ones w l at hw'
    unfold tilt at hm
    have hj' : (0:ℝ) < j := by exact_mod_cast hj
    nlinarith
  exact alarm_nn _ _ _ _ _

lemma odd_future (hx : X%2=1) (j : ℕ) : oddCount (T X) (time j X) = j := by
  have h₁ : oddCount X (time j X+1) = j+1 := by
    rw [oddCount,(time_data hx j).2,odd_at hx]
  rw [Nat.add_comm,oddCount_add] at h₁
  simp [oddCount,hx] at h₁
  omega

def fast (P : Finset ℕ) (b : ℝ) (n j : ℕ) :=
  P.filter fun X => (time j (U^[n] X):ℝ) < b*j

def crowded {l : ℕ} (j : ℕ) (w : Bits l) := j ≤ Rates.count w

theorem Law.fast (h : Law P n m z R δ) (hx : ∀ X ∈ P, X%2=1) (hj : 0 < j)
    (hm : 2*j ≤ m) (h₀ : 0 ≤ b) (hb : b < 2) :
    ((Starts.fast P b n j).card:ℝ) ≤ 4*exp (-fastRate b*j)*P.card := by
  let l := ⌊b*j⌋₊
  have hl : (l:ℝ) ≤ b*j := Nat.floor_le (by positivity)
  have hc : l ≤ m := by
    apply le_trans _ hm
    exact_mod_cast hl.trans (mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _))
  have hu : Starts.fast P b n j ⊆ P.filter (fun X => crowded j (future n l X)) := by
    intro X hp
    obtain ⟨ha,ht⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨ha,?_⟩
    rw [crowded,future,count_bits]
    exact (odd_future (odd_iter (hx _ ha) n) j).ge.trans (odd_mono _ (Nat.le_floor ht.le))
  apply (Nat.cast_le.mpr (card_le_card hu)).trans
  apply (h.events hc (fun w => j ≤ Rates.count w)).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [excess hj h₀ hb hl]

/-- The unobserved letters are all charged as ones. -/
lemma count_completed {l u : ℕ} (hl : l ≤ u) (X : ℕ) :
    oddCount X u + l ≤ oddCount X l + u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [oddCount_add]
  have := oddCount_le (T^[l] X) d
  omega

/-- A density bound on a completion, even if the last u-l bits are arbitrary. -/
lemma completion_tail {l u : ℕ} (hj : 0 < j) (h₀ : 0 ≤ b) (hb : b < 2)
    (hl : l ≤ u) (hu : (u:ℝ) ≤ 2*j)
    (he : 2*(u:ℝ)-l ≤ b*j) :
    prob (1/2) (fun w : Bits l => j+l ≤ Rates.count w+u) ≤ 2*exp (-fastRate b*j) := by
  have ht : 0 < tilt b := by unfold tilt; linarith
  have hl' : (l:ℝ) ≤ u := by exact_mod_cast hl
  have hs : 1/2 * (l:ℝ) ≤ j := by linarith
  rw [fastRate,← neg_mul]
  apply le_trans _ (alarm_mean fair_bias (le_refl l) hs ht (by unfold tilt; linarith))
  apply E_mono fair_bias
  intro w
  split
  · rename_i hw
    apply alarm_bad ht
    intro hq
    have hm := (abs_le.mp hq).2
    have hw' : (j:ℝ)+l ≤ Rates.count w+(u:ℝ) := by exact_mod_cast hw
    change (j:ℝ)+l ≤ ones w l+(u:ℝ) at hw'
    have hj' : (0:ℝ) < j := by exact_mod_cast hj
    unfold tilt at hm
    linarith only [he,hm,hw',mul_lt_mul_of_pos_right hb hj']
  exact alarm_nn _ _ _ _ _

def charged (a b : ℝ) := max b (2*b-a)

lemma charged_lt (hb : b < 2) (hg : b < 1+a/2) : charged a b < 2 :=
  max_lt hb (by linarith)

lemma charged_two (hb : b < 2) : charged 2 b = b := max_eq_left (by linarith)

def completed {l : ℕ} (j u : ℕ) (w : Bits l) : Prop := j+l ≤ Rates.count w+u

theorem Law.fast_partial (h : Law P n m z R δ) (hx : ∀ X ∈ P, X%2=1) (hj : 0 < j)
    (hm : a*j ≤ m) (h₀ : 0 ≤ b) (hb : b < 2) (hg : b < 1+a/2) :
    ((Starts.fast P b n j).card:ℝ) ≤ 4*exp (-fastRate (charged a b)*j)*P.card := by
  let u := ⌊b*j⌋₊
  let l := min u m
  have hl : l ≤ u := min_le_left _ _
  have hu : (u:ℝ) ≤ b*j := Nat.floor_le (by positivity)
  have h₁ : (u:ℝ) ≤ 2*j := hu.trans (mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _))
  have h₂ : 2*(u:ℝ)-l ≤ charged a b*j := by
    rcases le_total u m with hw|hw
    · rw [show l=u from min_eq_left hw,charged]
      linarith only [hu,mul_le_mul_of_nonneg_right (le_max_left b (2*b-a)) (Nat.cast_nonneg (α := ℝ) j)]
    rw [show l=m from min_eq_right hw,charged]
    linarith only [hu,hm,mul_le_mul_of_nonneg_right (le_max_right b (2*b-a))
      (Nat.cast_nonneg (α := ℝ) j)]
  have hc : Starts.fast P b n j ⊆ P.filter
      (fun X => completed j u (future n l X)) := by
    intro X hp
    obtain ⟨hX,ht⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hX,?_⟩
    rw [completed,future,count_bits]
    have hu' : j ≤ oddCount (T (U^[n] X)) u :=
      (odd_future (odd_iter (hx _ hX) n) j).ge.trans (odd_mono _ (Nat.le_floor ht.le))
    exact (Nat.add_le_add_right hu' _).trans (count_completed hl _)
  apply (Nat.cast_le.mpr (card_le_card hc)).trans
  apply (h.events (show l ≤ m from min_le_right u m) (fun w => j+l ≤ Rates.count w+u)).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hh := completion_tail hj (h₀.trans (le_max_left _ _)) (charged_lt hb hg) hl h₁ h₂
  unfold charged
  linarith only [hh]

end Starts

end
end Collatz.B2
