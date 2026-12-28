module

public import Weights.Clock

/-! Equality after four steps forces the period 2,1,2,4. If those
gaps fail, nine steps give a fresh initial bound with one quarter
unit saved in the duration estimate. -/

@[expose] public section

namespace Collatz.Weights
namespace Clock

open B2 Histories Function Finset Squares.Distances
open scoped Classical

noncomputable section

variable {x n b k m j s d t i a : ℕ}

lemma PhaseOne.back (h : PhaseOne n x b) (hw : Win (n+1) x) (hn : 0 < n)
    (ht : dur (n+1) x = b+2) (hg : (2:ℝ)^(b+2) ≤ 3*numerator (n+1) x) :
    dur n x = b ∧ lastGap n x = 2 := by
  have hb := h.time
  have hc := h.top
  have hp : 0 < (2:ℝ)^b := by positivity
  have hh := after n x
  have ha : lastGap n x ≠ 3 := by
    intro he
    have hu := two_floor hw (end_two (Or.inr (Or.inl he)))
    rw [ht] at hu
    exact (h.next hw hn).top.not_ge hu
  rw [pow_add,numerator_step] at hg
  have hm : dur n x + 3 > b := by
    by_contra! e
    linarith only [hp,hc,hg,shift (show 3+dur n x ≤ b by omega)]
  have hf : lastGap n x ≠ 4 := by
    intro he
    have hs := shift (show 2+dur n x ≤ b by omega)
    by_cases hy : U^[n] x % 3 = 2
    · have hu := four_floor hw hn he hy
      rw [ht,pow_add,numerator_step] at hu
      linarith only [hs,hc,hp,hu]
    have hu := h.extra (by omega) hy
    linarith only [hs,hg,hp,hu]
  omega

lemma PhaseTwo.back (h : PhaseTwo n x b)
    (hg : (2:ℝ)^(b+2) ≤ 2*numerator (n+1) x) :
    dur n x = b ∧ (2:ℝ)^b ≤ 3*numerator n x := by
  rw [pow_add,numerator_step] at hg
  have hb := h.time
  have ht : dur n x = b := by
    by_contra! e
    linarith only [hg,h.top,shift (show 1+dur n x ≤ b by omega)]
  rw [ht] at hg
  exact ⟨ht,by linarith only [hg]⟩
lemma PhaseThree.back (h : PhaseThree n x b) (hw : Win (n+2) x) (hn : 0 < n)
    (ht : dur (n+2) x = b+5) :
    dur n x + 1 = b ∧ (2:ℝ)^b ≤ 2*numerator n x ∧
      lastGap n x = 2 ∧ lastGap (n+1) x = 4 := by
  have h₄ := h.next (earlier hw (by omega) (by omega)) hn
  have hp : 0 < (2:ℝ)^b := by positivity
  have hf := h₄.top
  have hb := h₄.time
  have hd := h.time
  have hg := h.top
  have ha := after n x
  have he : dur (n+2) x = dur (n+1) x + lastGap (n+1) x := after _ _
  have hz := gap_pos hw.1 n
  have hu := power_le_numerator hw
  rw [ht, pow_add] at hu
  rw [pow_add] at hf
  have hv : ∀ g, numerator (g+2) x =
        3*numerator (g+1) x + 2^dur (g+1) x := fun g => numerator_step _ _
  rw [hv] at hu
  have hj : lastGap (n+1) x ≠ 3 ∧ lastGap (n+1) x ≠ 5 := by
    by_contra! e
    have h₅ := two_floor hw (end_two (Or.inr (by omega)))
    rw [ht,pow_add,hv] at h₅
    have hm := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hb
    rw [pow_add] at hm
    linarith only [h₅,hf,hp,hm]
  have hk : lastGap (n+1) x = 4 := by
    by_contra! e
    have hm := shift (show 1+dur (n+1) x ≤ b by omega)
    have h₃ := shift (show 2+dur n x ≤ b by omega)
    linarith only [hu,h₃,hp,hm,numerator_step n x,hg]
  have h₁ : dur (n+1) x = b+1 := by omega
  rw [h₁,pow_add] at hu
  have hy : U^[n+1] x % 3 ≠ 2 := by
    intro hr
    have h₅ := four_floor hw (by omega) hk hr
    rw [ht,pow_add,hv,h₁,pow_add] at h₅
    linarith only [h₅,hf,hp]
  have hj' : lastGap n x ≠ 1 ∧ lastGap n x ≠ 3 := by
    by_contra! e
    exact hy (end_two (by omega))
  have h₂ : lastGap n x = 2 := by
    by_contra! e
    have hs := shift (show 3+dur n x ≤ b by omega)
    linarith only [hu,hs,numerator_step n x,hg]
  refine ⟨by omega,?_,h₂,hk⟩
  have hs := shift (show 1+dur n x ≤ b by omega)
  linarith only [hs,numerator_step n x,hu]

lemma PhaseThree.high (h : PhaseThree n x b) (hw : Win (n+2) x) (hn : 0 < n)
    (hz : 23*(2:ℝ)^(b+4) ≤ 32*numerator (n+2) x) :
    (2:ℝ)^b ≤ 2*numerator n x := by
  have h₄ := h.next (earlier hw (by omega) (by omega)) hn
  have hp : 0 < (2:ℝ)^b := by positivity
  have hf := h₄.top
  have hb := h₄.time
  have hd := h.time
  have hg := h.top
  rw [pow_add] at hf
  rw [pow_add] at hz
  have hv : numerator (n+2) x =
        3*numerator (n+1) x + 2^dur (n+1) x := numerator_step _ _
  have hs : dur (n+1) x = b+2 := by
    by_contra! e
    have hm := shift (show 1+dur (n+1) x ≤ b+2 by omega)
    rw [pow_add] at hm
    linarith only [hm,hf,hv,hz,hp]
  rw [hs,pow_add] at hv
  linarith only [hz,hv,numerator_step n x,
    pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd]

def regular (n x : ℕ) : Prop :=
  lastGap n x = 2 ∧ lastGap (n+1) x = 1 ∧
    lastGap (n+2) x = 2 ∧ lastGap (n+3) x = 4

theorem PhaseOne.equality (h : PhaseOne n x b) (hw : Win (n+4) x) (hn : 0 < n)
    (ht : dur (n+4) x = b+9) : dur n x = b ∧ regular n x := by
  have hw' : Win (n+1) x := earlier hw (by omega) (by omega)
  have h₂ := h.next hw' hn
  have h₃ : PhaseThree (n+2) x (b+4) :=
    h₂.next (earlier hw (by omega) (by omega)) (by omega)
  obtain ⟨ht',hg,hc,hd⟩ := h₃.back hw (by omega) ht
  obtain ⟨hs,hb⟩ := h₂.back hg
  obtain ⟨hu,ha⟩ := h.back hw' hn hs hb
  have he : dur (n+2) x = dur (n+1) x + lastGap (n+1) x := after _ _
  exact ⟨hu,ha,by omega,hc,hd⟩

lemma PhaseOne.restart (h : PhaseOne n x b) (hw : Win (n+4) x) (hn : 0 < n)
    (ht : dur n x ≠ b) : PhaseFour (n+4) x (b+8) := by
  have he := (h.round hw hn).time
  have hs := mt (fun e => (h.equality hw hn e).1) ht
  refine ⟨by omega,?_⟩
  by_contra! hh
  have hw' : Win (n+1) x := earlier hw (by omega) (by omega)
  have h₂ := h.next hw' hn
  have h₃ : PhaseThree (n+2) x (b+4) :=
    h₂.next (earlier hw (by omega) (by omega)) (by omega)
  obtain ⟨hv,hg⟩ := h₂.back (h₃.high hw (by omega) hh)
  exact ht (h.back hw' hn hv hg).1

theorem PhaseOne.skip (h : PhaseOne n x b) (hw : Win (n+9) x) (hn : 0 < n)
    (ht : ¬ regular n x) : PhaseOne (n+9) x (b+20) := by
  have he : Win (n+4) x := earlier hw (by omega) (by omega)
  have hh := mt (fun e => (h.equality he hn e).2) ht
  have ha := h.round he hn
  have hu := ha.restart (earlier hw (by omega) (by omega)) (by omega) hh
  exact hu.next hw

def extreme : ℕ → List ℕ
  | 0 => [2]
  | q+1 => extreme q ++ [2,1,2,4]

lemma regular_word (h : regular n x) : itinerary 4 (U^[n] x) = [2,1,2,4] := by
  rcases h with ⟨a₁,a₂,a₃,a₄⟩
  unfold lastGap at *
  rw [show n+3=n+2+1 by omega,iterate_succ_apply',iterate_succ_apply',iterate_succ_apply'] at a₄
  rw [show n+2=n+1+1 by omega,iterate_succ_apply',iterate_succ_apply'] at a₃
  rw [iterate_succ_apply'] at a₂
  change [exponent (U^[n] x),exponent (U (U^[n] x)),exponent (U (U (U^[n] x))),
    exponent (U (U (U (U^[n] x))))] = _
  rw [a₁,a₂,a₃,a₄]

lemma along (hw : Win (4*k+1) x) : PhaseOne (4*k+1) x (9*k+2) := by
  induction k with
  | zero => exact initial hw
  | succ k ih =>
    rw [show 4*(k+1)+1 = 4*k+1+4 by omega] at hw ⊢
    rw [show 9*(k+1)+2 = 9*k+2+9 by omega]
    exact (ih (hw.prefix (by omega))).round hw (by omega)

theorem unique_extreme (hw : Win (4*k+1) x) (ht : dur (4*k+1) x = 9*k+2) :
    itinerary (4*k+1) x = extreme k := by
  induction k with
  | zero =>
    change [exponent x] = [2]
    change dur 1 x = 2 at ht
    simpa [dur,itinerary] using ht
  | succ k ih =>
    rw [show 4*(k+1)+1 = 4*k+1+4 by omega] at hw ht ⊢
    rw [show 9*(k+1)+2 = 9*k+2+9 by omega] at ht
    have hv : Win (4*k+1) x := hw.prefix (by omega)
    obtain ⟨ha,hb⟩ := (along hv).equality hw (by omega) ht
    rw [itinerary_append,ih hv ha,regular_word hb,extreme]

lemma regular_span (h : regular n x) :
    dur (n+4) x = dur n x + 9 := by
  rcases h with ⟨a₁,a₂,a₃,a₄⟩
  rw [after (n+3),after (n+2),after (n+1),after n,a₁,a₂,a₃,a₄]

end
end Clock
end Collatz.Weights
