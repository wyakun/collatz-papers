module

public import Records.TailBound
public import Collatz.IntegerWindow.Lifts
public import Collatz.Rees.Actual

/-! Actual starts, prescribed parity strings and the schedules in the integer lift theorem. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open IntegerWindow Matching
variable {n S X Y j : ℕ} {t : ℝ} {w : Bits S}

def marks (w : Bits S) := (range S).filter fun i => input w i = 1

lemma marks_bits (X S : ℕ) : marks (bits X S) = dates S X := by
  ext i
  rw [marks,dates,mem_filter,mem_filter,mem_range]
  by_cases hi : i < S
  · simp [input,hi,bits]
  simp [hi]

lemma mark_inj {v : Bits S} (he : marks w = marks v) : w = v := by
  funext i
  have h : i.val ∈ marks w ↔ i.val ∈ marks v := by rw [he]
  rw [marks,marks,mem_filter,mem_filter,mem_range] at h
  cases he₁ : w i <;> cases he₂ : v i <;> simp [input,i.isLt,he₁,he₂] at h ⊢

lemma dates_bits : dates S X = marks w ↔ bits X S = w := by
  rw [← marks_bits]
  exact ⟨mark_inj,fun h => by rw [h]⟩

lemma dates_good (hx : X%2=1) (hs : 0 < S) (he : oddCount X S=n) :
    dates S X ∈ words n S :=
  good.mpr ⟨filter_subset _ _,(dates_card _ _).trans he,by simp [dates,hs,hx]⟩

lemma legal_word (ha : actual n t w) (hn : 0 < n) : marks w ∈ words n S := by
  obtain ⟨hc,X,⟨rfl,hp⟩,_⟩ := ha
  have hs : 0 < S := by have := count_le (bits X S); omega
  rw [marks_bits]
  exact dates_good hp.start_odd hs ((count_bits X S).symm.trans hc)

lemma reading (hw : marks w ∈ words n S) (j : ℕ) :
    bits (lift n S j (marks w)) S = w :=
  dates_bits.mp (lift_data hw j).1

lemma clock (hx : X%2=1) (hn : 0 < n) (he : oddCount X S=n) (ho : T^[S] X%2=1) :
    U^[n] X = T^[S] X := by
  have hs : 0 < S := by have := oddCount_le X S; omega
  have hw := dates_good hx hs he
  have hf := (dates_iff hw).mpr (rfl : dates S X = _)
  have hu := hf.syr (first hw) (by rwa [terminal hw]) le_rfl
  rwa [terminal hw] at hu

lemma bits_odd (ha : actual n t (bits X S)) (hn : 0 < n) : X%2=1 := by
  have hw := legal_word ha hn
  exact ((dates_iff hw).mpr (marks_bits _ _).symm).starts_odd (first hw) hn

lemma clock_unique (hx : oddCount X S=n) (ho : T^[S] X%2=1)
    (hy : oddCount X Y=n) (hp : T^[Y] X%2=1) : S=Y := by
  rcases lt_trichotomy S Y with h|h|h
  · have he := odd_mono X (show S+1 ≤ Y from h)
    rw [oddCount,ho,hx,hy] at he
    omega
  · exact h
  have he := odd_mono X (show Y+1 ≤ S from h)
  rw [oddCount,hp,hy,hx] at he
  omega

lemma schedule_num (hw : marks w ∈ words n S) :
    (schedule S (marks w)).B n = num w := by
  obtain ⟨X,rfl⟩ := realize w
  rw [marks_bits] at hw ⊢
  have hf := (dates_iff hw).mpr (rfl : dates S X = _)
  have h₁ := hf.affine (le_refl n)
  have he := (dates_card S X).symm.trans (good.mp hw).2.1
  rw [terminal hw,M,N] at h₁
  rw [num_bits]
  have h₂ := Collatz.affine X S
  rw [he] at h₂
  exact Nat.add_left_cancel (h₁.symm.trans h₂)

lemma clock_actual (ha : actual n t (bits X S)) (hn : 0 < n) (ho : T^[S] X%2=1) :
    U^[n] X = T^[S] X ∧ oddCount X S = n ∧ X%2=1 ∧
    Record n (T^[S] X) (rate X S) (biasTerm X S) t := by
  have hx := bits_odd ha hn
  obtain ⟨he,hw⟩ := lift_record (X := X) rfl ho hx hn ha
  refine ⟨clock hx hn he ho,he,hx,?_⟩
  have hp := odd_segment hx ho
  rw [he] at hp
  cases n with
  | zero => omega
  | succ n => exact (record_iff hp).mpr hw

lemma actual_iff (hn : 0 < n) (ho : T^[S] X%2=1) :
    actual n t (bits X S) ↔ X%2=1 ∧ oddCount X S=n ∧
      Record n (U^[n] X) (rate X S) (biasTerm X S) t := by
  constructor
  · intro h
    obtain ⟨he,hc,hx,hr⟩ := clock_actual h hn ho
    exact ⟨hx,hc,by rwa [he]⟩
  rintro ⟨hx,hc,hr⟩
  exact ⟨(count_bits _ _).trans hc,X,odd_read hx ho rfl,by rwa [clock hx hn hc ho] at hr⟩

end Starts

end
end Collatz.B2
