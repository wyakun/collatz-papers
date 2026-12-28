module

public import Histories.ClockBound
public import Histories.Parent

/-! A four-phase duration estimate. At a putative overrun the next
exponent must be four. In that one case the last two steps supply
a lower bound stronger than the one-step estimate. -/

@[expose] public section

namespace Collatz.Weights
namespace Clock

open B2 Histories Function Finset

noncomputable section

variable {x y n b i m k : ℕ}

lemma end_two (h : lastGap n x = 1 ∨ lastGap n x = 3 ∨ lastGap n x = 5) :
    U^[n+1] x % 3 = 2 := by
  have he := last_eq n x
  rcases h with h|h|h <;> rw [h] at he <;> norm_num only at he <;> omega

lemma two_floor (h : Win (n+1) x) (hy : U^[n+1] x % 3 = 2) :
    (2:ℝ)^dur (n+1) x ≤ 2 * numerator (n+1) x := by
  have hl : legal (U^[n+1] x) 1 := by unfold legal; rw [pow_one]; omega
  have hi := entry_le (n := n) (a := 1) (by omega) (U^[n+1] x)
  rw [entry,ite_eq_left hl,up,pow_one,← h.2.1] at hi
  have hb : 1/2 ≤ bias (n+1) x := by linarith [table_nn n (prev (U^[n+1] x) 1)]
  rw [numerator]
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^dur (n+1) x)]

lemma four_floor (h : Win (n+1) x) (hn : 0 < n) (hg : lastGap n x = 4)
    (hu : U^[n] x % 3 = 2) :
    (7:ℝ)*2^dur (n+1) x ≤ 16 * numerator (n+1) x := by
  have he := last_eq n x
  rw [hg] at he
  norm_num only at he
  have hl : legal (U^[n+1] x) 2 := by
    have ht := congrArg (· % 3) he
    rw [Nat.mul_mod,Nat.add_mod (3*U^[n] x),Nat.mul_mod 3] at ht
    refine ⟨by decide,?_⟩
    rw [Nat.mul_mod]
    norm_num only at ht ⊢
    omega
  have hp : prev (U^[n+1] x) 2 % 3 ≠ 0 := by
    have hv := (legal_step hl).2
    norm_num only at hv
    have hs : U^[n] x = 4 * prev (U^[n+1] x) 2 + 1 := by omega
    rw [hs] at hu
    omega
  have hf : 1/4 ≤ table n (prev (U^[n+1] x) 2) := by
    nth_rw 1 [← Nat.sub_add_cancel hn]
    exact table_floor _ hp
  have hi := entry_le (n := n) (a := 2) (by omega) (U^[n+1] x)
  rw [entry,ite_eq_left hl,up,← h.2.1] at hi
  have hb : 7/16 ≤ bias (n+1) x := by linarith
  rw [numerator]
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^dur (n+1) x)]

lemma shift (h : i+n ≤ b) : (2:ℝ)^i * 2^n ≤ 2^b := by
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

lemma shift_back (h : b+i ≤ n) : (2:ℝ)^b * 2^i ≤ 2^n := by
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

lemma after (n x : ℕ) : dur (n+1) x = dur n x + lastGap n x := dur_succ n x

def spill (n x b : ℕ) : Prop :=
  dur n x + 1 = b → U^[n] x % 3 ≠ 2 → 2 * numerator n x < (2:ℝ)^b

lemma short_step (hw : Win (n+1) x) (hn : 0 < n)
    (hb : dur n x ≤ b) (hm : 8 * numerator n x < 5 * (2:ℝ)^b)
    (he : spill n x b) : dur (n+1) x ≤ b+2 := by
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
  have hpos : 0 < (2:ℝ)^b := by positivity
  have hc := numerator_step n x
  have hd := after n x
  have hf := power_le_numerator hw
  by_contra! hg
  have hs : dur (n+1) x = b+3 := by
    by_contra! hu
    have hp := shift_back (show b+4 ≤ dur (n+1) x by omega)
    linarith only [hp,hf,hh,hc,hm,hpos]
  have hp := shift_back hs.ge
  have ha : lastGap n x ≠ 3 ∧ lastGap n x ≠ 5 := by
    by_contra! ha
    have hu := two_floor hw (end_two (Or.inr (by omega)))
    linarith only [hp,hu,hh,hc,hm,hpos]
  by_cases h : lastGap n x = 4
  · by_cases hr : U^[n] x % 3 = 2
    · have hu := four_floor hw hn h hr
      linarith only [hp,hu,hh,hc,hm,hpos]
    have hu := he (by omega) hr
    have hv := shift (show 1+dur n x ≤ b by omega)
    linarith only [hp,hf,hv,hc,hu]
  have hv := shift (show 3+dur n x ≤ b by omega)
  linarith only [hp,hf,hv,hc,hm]

lemma spill_succ (hb : dur n x ≤ b) (hm : 2 * numerator n x < (2:ℝ)^b) :
    spill (n+1) x (b+2) := by
  intro he hu
  have hd := after n x
  have hl : dur n x < b := by
    by_contra! h
    exact hu (end_two (Or.inl (by omega)))
  have h := shift (show 1+dur n x ≤ b by omega)
  rw [pow_add]
  linarith only [h,hm,numerator_step n x]

lemma long_step (hw : Win (n+1) x)
    (hb : dur n x ≤ b) (hm : 32 * numerator n x < 23 * (2:ℝ)^b) :
    dur (n+1) x ≤ b+3 ∧ 5*numerator (n+1) x < 2*(2:ℝ)^(b+3) ∧
      (dur (n+1) x = b+3 → 3*numerator (n+1) x < (2:ℝ)^(b+3)) := by
  have hpos : 0 < (2:ℝ)^b := by positivity
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
  have hc := numerator_step n x
  have hf := power_le_numerator hw
  have hd := after n x
  rw [pow_add]
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have hp := shift_back (show b+4 ≤ dur (n+1) x by omega)
    linarith only [hp,hf,hh,hc,hm,hpos]
  · linarith only [hh,hc,hm,hpos]
  intro he
  by_cases hu : dur n x = b
  · have h := two_floor hw (end_two (Or.inr (Or.inl (by omega))))
    have hp := shift_back he.ge
    linarith only [hp,h,hh,hc,hm,hpos]
  have hv := shift (show 1+dur n x ≤ b by omega)
  linarith only [hv,hc,hm,hpos]

def limit (n : ℕ) := (9*n-1)/4

structure PhaseOne (n x b : ℕ) : Prop where
  time : dur n x ≤ b
  top : 5*numerator n x < 2*(2:ℝ)^b
  tight : dur n x = b → 3*numerator n x < (2:ℝ)^b
  extra : dur n x + 2 = b → U^[n] x % 3 ≠ 2 → 3*numerator n x < (2:ℝ)^b

structure PhaseTwo (n x b : ℕ) : Prop where
  time : dur n x ≤ b
  top : 2*numerator n x < (2:ℝ)^b

structure PhaseThree (n x b : ℕ) : Prop where
  time : dur n x ≤ b
  top : 8*numerator n x < 5*(2:ℝ)^b
  extra : spill n x b

structure PhaseFour (n x b : ℕ) : Prop where
  time : dur n x ≤ b
  top : 32*numerator n x < 23*(2:ℝ)^b

lemma initial (hw : Win 1 x) : PhaseOne 1 x 2 := by
  have hd : dur 1 x < 3 := (duration_bound (k := 0) hw).2.2
  refine ⟨by omega,?_,fun _ => ?_,fun _ _ => ?_⟩ <;> rw [numerator_one] <;> norm_num

lemma PhaseOne.next (h : PhaseOne n x b) (hw : Win (n+1) x) (hn : 0 < n) :
    PhaseTwo (n+1) x (b+2) := by
  have hp : 0 < (2:ℝ)^b := by positivity
  have he : 2*numerator n x < (2:ℝ)^b := by linarith only [h.top,hp]
  refine ⟨short_step hw hn h.time (by linarith only [he,hp]) (fun _ _ => he),?_⟩
  rw [pow_add,numerator_step]
  rcases h.time.eq_or_lt with e|e
  · rw [e]
    linarith only [h.tight e]
  linarith only [shift (by omega : 1+dur n x ≤ b),h.top,hp]

lemma PhaseTwo.next (h : PhaseTwo n x b) (hw : Win (n+1) x) (hn : 0 < n) :
    PhaseThree (n+1) x (b+2) := by
  have hp : 0 < (2:ℝ)^b := by positivity
  have he := h.top
  refine ⟨short_step hw hn h.time (by linarith only [he,hp]) (fun _ _ => he),
    ?_,spill_succ h.time he⟩
  rw [pow_add,numerator_step]
  linarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h.time,he]

lemma PhaseThree.next (h : PhaseThree n x b) (hw : Win (n+1) x) (hn : 0 < n) :
    PhaseFour (n+1) x (b+2) := by
  refine ⟨short_step hw hn h.time h.top h.extra,?_⟩
  rw [pow_add,numerator_step]
  linarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h.time,h.top]

lemma PhaseFour.next (h : PhaseFour n x b) (hw : Win (n+1) x) :
    PhaseOne (n+1) x (b+3) := by
  obtain ⟨ht,hm,hg⟩ := long_step hw h.time h.top
  refine ⟨ht,hm,hg,?_⟩
  intro hc he
  have hd := h.time
  have hf := after n x
  have hu : dur n x ≠ b := fun e => he (end_two (Or.inl (by omega)))
  rw [pow_add,numerator_step]
  linarith only [shift (show 1+dur n x ≤ b by omega),h.top,
    show 0 < (2:ℝ)^b by positivity]

lemma earlier (hw : Win m x) (hn : 0 < n) (hm : n ≤ m) : Win n x := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  subst m
  exact hw.prefix hn

lemma PhaseOne.round (h : PhaseOne n x b) (hw : Win (n+4) x) (hn : 0 < n) :
    PhaseOne (n+4) x (b+9) := by
  have h₂ := h.next (earlier hw (by omega) (by omega)) hn
  have h₃ := h₂.next (earlier hw (by omega) (by omega)) (by omega)
  have h₄ := h₃.next (earlier hw (by omega) (by omega)) (by omega)
  exact h₄.next hw

lemma PhaseOne.span (h : PhaseOne n x b) (hw : Win (n+k) x) (hn : 0 < n) :
    4 * dur (n+k) x ≤ 4*b + 9*k := by
  induction k using Nat.strong_induction_on generalizing n b with
  | ind k ih =>
    by_cases hk : 4 ≤ k
    · have he : n+k=n+4+(k-4) := by omega
      rw [he] at hw ⊢
      have hu := ih (k-4) (by omega) (h.round (earlier hw (by omega) (by omega)) hn) hw
        (by omega)
      omega
    have ha := h.time
    by_cases ht : k = 0
    · subst k; rw [Nat.add_zero]; omega
    have h₂ := h.next (earlier hw (by omega) (by omega)) hn
    have hb := h₂.time
    by_cases ht : k = 1
    · subst k; omega
    have h₃ := h₂.next (earlier hw (by omega) (by omega)) (by omega)
    have hc : dur (n+2) x ≤ b+4 := h₃.time
    by_cases ht : k = 2
    · subst k; omega
    have h₄ := h₃.next (earlier hw (by omega) (by omega)) (by omega)
    have hd : dur (n+3) x ≤ b+6 := h₄.time
    rw [show k=3 by omega]
    omega

theorem sharp_duration (hw : Win n x) : 4 * dur n x < 9*n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n from hw.depth)
  subst n
  have := (initial (earlier hw (by decide) (by omega))).span hw (by decide)
  omega

theorem uniform (hw : Win n x) : dur n x ≤ limit n := by
  have := sharp_duration hw
  unfold limit
  omega

theorem through_thirteen (hw : Win n x) (hn : n ≤ 13) : dur n x ≤ 29 := by
  have := sharp_duration hw
  omega

end
end Clock
end Collatz.Weights
