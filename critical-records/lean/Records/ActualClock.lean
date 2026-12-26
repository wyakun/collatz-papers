module

public import Records.IntegerCode
public import Collatz.Continuation.Transfer

/-! The duration, intercept and normalized record on an actual integer. Every gap is the exact two-adic exponent of the accelerated iterate. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open Squares.Distances
variable {n k S X : ℕ} {t u : ℝ}

def time (n X : ℕ) := (itinerary n X).sum
def growth (n X : ℕ) := rate X (time n X)
def intercept (n X : ℕ) := biasTerm X (time n X)
def retained (n : ℕ) (t : ℝ) (X : ℕ) :=
  X%2=1 ∧ Record n (U^[n] X) (growth n X) (intercept n X) t

lemma odd_iter (hx : X%2=1) (n : ℕ) : U^[n] X%2=1 := by
  cases n with
  | zero => exact hx
  | succ n => rw [iterate_succ_apply']; exact odd_part _

lemma time_add (n k X : ℕ) :
    time (n+k) X = time n X + time k (U^[n] X) := by
  simp [time,itinerary_append]

lemma time_data (hx : X%2=1) (n : ℕ) :
    T^[time n X] X = U^[n] X ∧ oddCount X (time n X) = n := by
  induction n with
  | zero => simp [time,itinerary]
  | succ n ih =>
    have hs : time (n+1) X = time n X + exponent (U^[n] X) := by
      rw [time_add]; simp [time,itinerary]
    obtain ⟨ht,hc⟩ := single_gap (odd_iter hx n) (Continuation.exponent_pos hx n)
      (exponent_eq _)
    rw [hs,iterate_split,oddCount_add,ih.1,ih.2,ht,hc,iterate_succ_apply']
    exact ⟨rfl,rfl⟩

lemma odd_at (hx : X%2=1) (n : ℕ) : T^[time n X] X % 2=1 := by
  rw [(time_data hx n).1]
  exact odd_iter hx n

lemma time_ge (hx : X%2=1) (n : ℕ) : n ≤ time n X :=
  (time_data hx n).2.ge.trans (oddCount_le _ _)

lemma time_eq (hx : X%2=1) (hc : oddCount X S=n) (ho : T^[S] X%2=1) : time n X=S :=
  clock_unique (time_data hx n).2 (odd_at hx n) hc ho

lemma actual_at (hn : 0 < n) (hx : X%2=1) :
    actual n t (bits X (time n X)) ↔ retained n t X := by
  rw [actual_iff hn (odd_at hx n),and_iff_right (time_data hx n).2]
  rfl

lemma retained_at (hn : 0 < n) (ha : actual n t (bits X S)) (ho : T^[S] X%2=1) :
    retained n t X ∧ time n X=S := by
  have hx := bits_odd ha hn
  have ht := time_eq hx ((count_bits _ _).symm.trans ha.1) ho
  exact ⟨(actual_at hn hx).mp (by rwa [ht]),ht⟩

lemma path_actual (hx : X%2=1) (n : ℕ) :
    Path X (U^[n] X) n (growth n X) (intercept n X) := by
  have hp := odd_segment hx (odd_at hx n)
  rw [(time_data hx n).1,(time_data hx n).2] at hp
  exact hp

lemma actual_growth (hx : X%2=1) (n : ℕ) :
    growth n X = 3^n/(2:ℝ)^time n X := by
  rw [growth,rate_eq,(time_data hx n).2]

lemma growth_positive (n X : ℕ) : 0 < growth n X := rate_pos _ _

lemma intercept_bounds (hx : X%2=1) (n : ℕ) :
    0 ≤ intercept n X ∧ intercept n X ≤ (3/2:ℝ)^n-1 :=
  (path_actual hx n).intercept

lemma retained_mono (h : retained n t X) (hu : u ≤ t) : retained n u X :=
  ⟨h.1,h.2.1,h.2.2.1,(mul_le_mul_of_nonneg_right hu (growth_positive _ _).le).trans h.2.2.2⟩

lemma retained_prefix (hn : 0 < n) (h : retained (n+k) t X) : retained n t X := by
  have hx := h.1
  have hp := path_actual hx (n+k)
  have hw : Wins (U^[n+k] X) (n+k) (growth (n+k) X) (intercept (n+k) X) t := by
    have h₁ := h.2
    have hl : 0 < n+k := by omega
    generalize n+k = j at h₁ hl hp ⊢
    cases j with
    | zero => omega
    | succ j => exact (record_iff hp).mp h₁
  have hg : growth (n+k) X = growth n X * growth k (U^[n] X) := by
    rw [growth,time_add,rate_split,(time_data hx n).1]; rfl
  have hb : intercept (n+k) X = intercept n X * growth k (U^[n] X) +
      intercept k (U^[n] X) := by
    rw [intercept,time_add,bias_split,(time_data hx n).1]; rfl
  rw [Nat.add_comm n k,iterate_add_apply,Nat.add_comm k n,hg,hb] at hw
  have hu := Wins.prefix (path_actual (odd_iter hx n) k) hw
  refine ⟨hx,?_⟩
  cases n with
  | zero => omega
  | succ n => exact (record_iff (path_actual hx _)).mpr hu

end Starts

end
end Collatz.B2
