module

public import Collatz.Barrier.Tests

/-!
# Reversing the last pairs at the first strict crossing
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

open Rates Powers

variable {p : ℝ} {A B z : ℝ} {m n t j k : ℕ}

def crossing (A B z : ℝ) (t k : ℕ) (w : Bits m) :=
  count w = k ∧ z < position A B w t ∧ ∀ j < t, position A B w j ≤ z

lemma position_reverse (A B : ℝ) (w : Bits m) (hm : m = 2*t) (hj : j ≤ t) :
    position A B w j + position A B (revBits w) (t-j) =
    position A B (revBits w) t := by
  have e := ones_rev (revBits w) (show 2*j ≤ m by omega)
  rw [rev_rev,show m-2*j=2*(t-j) by omega] at e
  have e' : (ones w (2*j):ℝ) + ones (revBits w) (2*(t-j)) = count (revBits w) :=
    by exact_mod_cast e
  unfold position
  rw [Nat.cast_sub hj,← hm]
  change (A*j+B*ones w (2*j)) + (A*((t:ℝ)-j)+B*ones (revBits w) (2*(t-j))) =
    A*t+B*count (revBits w)
  rw [← e']
  ring

theorem reverse_positive (w : Bits m) (hm : m = 2*t)
    (he : crossing A B z t k (revBits w)) :
    count w = k ∧ ∀ j : ℕ, 1 ≤ j → j ≤ t → 0 < position A B w j := by
  refine ⟨(count_rev w).symm.trans he.1,fun j hj hj' => ?_⟩
  linarith only [he.2.1,he.2.2 (t-j) (by omega),position_reverse A B w hm hj']

lemma restricted_prefix (u : Bits m) (v : Bits n) (h : 2*j ≤ m)
    (he : ∀ i : ℕ, 1 ≤ i → i ≤ j → 0 < position A B (Fin.append u v) i) :
    ∀ i : ℕ, 1 ≤ i → i ≤ j → 0 < position A B u i := by
  intro i hi hi'
  specialize he i hi hi'
  rwa [position,ones_append_left _ _ (by omega),← position] at he

lemma last_atom (hp : Bias p) (u : Bits m) (P : Bits (m+n) → Prop)
    (hc : ∀ v : Bits n, P (Fin.append u v) → count (Fin.append u v) = k) :
    prob p (fun v => P (Fin.append u v)) ≤ (1 / varBit p) / rt n := by
  refine le_trans (b := atom p n (k-count u)) ?_ ((le_div_iff₀ (rt_pos n)).mpr (atom_upper hp _ _))
  refine prob_mono hp fun v hv => ?_
  have h := hc v hv
  rw [count_append] at h
  omega

end

end Collatz.Barrier
