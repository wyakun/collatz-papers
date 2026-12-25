module

public import Collatz.Barrier.Atom

/-!
# Overshoot and the typical set at the exit
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

open Rates Powers

variable {m t k : ℕ} {A B z L p w : ℝ}

/-- Typicality is imposed only at the time t. -/
structure Candidate (A B z L p w : ℝ) (m t k : ℕ) : Prop where
  lo : m ≤ t
  hi : t ≤ 3*m
  typical : |(k:ℝ)-2*p*t| ≤ w
  above : z < A*t+B*k
  over : A*t+B*k ≤ z+L

lemma jump (h : |A| ≤ L) (h' : |A+2*B| ≤ L)
    (v : Bits m) (ht : 2*(t+1) ≤ m) :
    |position A B v (t+1) - position A B v t| ≤ L := by
  have he : 2*(t+1) = 2*t+1+1 := by omega
  unfold position
  rw [he,ones_succ v (by omega : 2*t+1 < m),ones_succ v (by omega : 2*t < m)]
  rw [abs_le] at h h' ⊢
  cases v ⟨2*t,by omega⟩ <;> cases v ⟨2*t+1,by omega⟩ <;>
    simp only [Bool.toNat_true,Bool.toNat_false] <;> push_cast <;> constructor <;> linarith

theorem candidate_of_crossing (h : |A| ≤ L) (h' : |A+2*B| ≤ L)
    (v : Bits (2*t)) (hv : crossing A B z t k v)
    (ht : 0 < t) (hm : m ≤ t) (hu : t ≤ 3*m) (hw : |(k:ℝ)-2*p*t| ≤ w) :
    Candidate A B z L p w m t k := by
  have he : position A B v t = A*t+B*k := by
    change A*t+B*(count v) = _
    rw [hv.1]
  refine ⟨hm,hu,hw,he ▸ hv.2.1,?_⟩
  rw [← he]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  linarith only [hv.2.2 j (by omega), (abs_le.mp (jump h h' v (t := j) le_rfl)).2]

end

end Collatz.Barrier
