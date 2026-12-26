module

public import Records.ActualClock
public import Records.OddClasses

/-! Positive exponent lists, their two least representatives and all lifts. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Gaps
open Rees Matching IntegerWindow Starts Fourier

open Squares.Distances Schedule

variable {n S i X Y : ℕ} {t : ℝ} {F : Schedule} {A : List ℕ}

lemma entry (n X i : ℕ) (hi : i < n) :
    (itinerary n X)[i]'(by simpa using hi) = exponent (U^[i] X) := by
  induction n generalizing X i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [itinerary,List.getElem_cons_succ,iterate_succ_apply]
      exact ih _ _ (by omega)

lemma positive_list (hx : X%2=1) (n : ℕ) :
    ∀ a ∈ itinerary n X, 0 < a := by
  induction n generalizing X with
  | zero => simp [itinerary]
  | succ n ih =>
    rw [itinerary,List.forall_mem_cons]
    exact ⟨Continuation.exponent_pos hx 0,ih (odd_part _)⟩

lemma list_schedule (ha : ∀ a ∈ A, 0 < a) :
    ∃ F : Schedule, F.E 0=0 ∧ ∀ i (hi : i < A.length), F.gap i = A[i] := by
  let g (i : ℕ) := if hi : i < A.length then A[i] else 1
  have hg (i : ℕ) : 0 < g i := by
    unfold g
    split
    · exact ha _ (List.getElem_mem _)
    exact Nat.zero_lt_one
  refine ⟨ofGaps g hg,ofGaps_start _ _,fun i hi => ?_⟩
  rw [ofGaps_gap]
  exact dite_eq_left hi

lemma list_spec (hf : ∀ i (hi : i < A.length), F.gap i = A[i]) (X : ℕ) :
    F.Prescribed A.length X ↔ X%2=1 ∧ itinerary A.length X = A := by
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,List.ext_getElem (itinerary_length _ _) ?_⟩
    intro i hi hi'
    rw [entry _ _ _ hi',h i hi',hf i hi']
  rintro ⟨hx,h⟩
  refine ⟨hx,fun i hi => ?_⟩
  rw [← entry _ _ i hi,hf i hi]
  simp only [h]

/-- Positive lists of prescribed exponents. Both least representatives
and the common lifting parameter are explicit. -/
theorem list_pair (ha : ∀ a ∈ A, 0 < a) (hn : 0 < A.length) :
    ∃ x y : ℕ, x%2=1 ∧ x < N (A.sum+1) ∧ y%2=1 ∧ y < 2*M A.length ∧
      ∀ X Y : ℕ, (X%2=1 ∧ itinerary A.length X=A) ∧ U^[A.length] X=Y ↔
        ∃ j : ℕ, X=x+N (A.sum+1)*j ∧ Y=y+2*M A.length*j := by
  obtain ⟨F,h₀,hf⟩ := list_schedule ha
  obtain ⟨hx,_,hy⟩ := actual_pair h₀ hn
  have hs : A.sum = F.E A.length := by
    obtain ⟨ht,ho⟩ := (prescribed_iff h₀ hn).mp hx
    have he := time_eq hx.1 (times ht h₀ le_rfl).1 ho
    rwa [time,((list_spec hf _).mp hx).2] at he
  have hodd := odd_iter hx.1 A.length
  rw [hy] at hodd
  rw [hs]
  refine ⟨_,_,hx.1,F.initial_lt _,hodd,?_,fun X Y => ?_⟩
  · have := F.u_lt A.length
    rw [Schedule.final,fixBit]
    split <;> simp only [mul_one,mul_zero] <;> omega
  rw [← list_spec hf]
  exact paired h₀ hn

lemma same_list (hn : 0 < n) (hx : X%2=1) (hs : time n X=S) :
    Y%2=1 ∧ itinerary n Y = itinerary n X ↔
      bits Y S = bits X S ∧ T^[S] Y%2=1 := by
  have hc := (time_data hx n).2
  have ho := odd_at hx n
  rw [hs] at hc ho
  have hw := dates_good hx (by have := oddCount_le X S; omega : 0 < S) hc
  have h₀ := first hw
  have he := terminal hw
  have h (Z : ℕ) :
      (schedule S (dates S X)).Prescribed n Z ↔
        bits Z S = bits X S ∧ T^[S] Z%2=1 := by
    rw [prescribed_iff h₀ hn,he,dates_iff hw,← marks_bits X S,dates_bits]
  have hp := (h X).mpr ⟨rfl,ho⟩
  rw [← h Y]
  constructor
  · rintro ⟨hy,hy'⟩
    refine ⟨hy,fun i hi => ?_⟩
    rw [← hp.2 i hi,← entry _ _ _ hi,← entry _ X _ hi]
    simp only [hy']
  intro hy
  refine ⟨hy.1,List.ext_getElem (by simp) ?_⟩
  intro i hi _
  have hi' : i < n := by simpa using hi
  rw [entry _ _ _ hi',entry _ _ _ hi',hy.2 i hi',hp.2 i hi']

theorem retained_list (hn : 0 < n) (hx : X%2=1) (hy : Y%2=1)
    (he : itinerary n X=itinerary n Y) : retained n t X ↔ retained n t Y := by
  have h := ((same_list (Y := X) hn hy rfl).mp ⟨hx,he⟩).1
  rw [← actual_at hn hx,← actual_at hn hy,show time n X=time n Y from congrArg List.sum he,h]

end Gaps

end
end Collatz.B2
