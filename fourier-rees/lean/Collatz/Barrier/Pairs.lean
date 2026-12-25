module

public import Collatz.Barrier.Centered
public import Collatz.Rates.Blocks
public import Collatz.Rates.Atoms

/-!
# A biased binary word read two letters at a time
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

open Rates Powers

variable {p : ℝ} (hp : Bias p) (A B : ℝ) {m n : ℕ}

def pairLaw (hp : Bias p) : Sample (Bits 2) where
  labels := univ
  w := wt p
  nonneg w _ := (wt_pos hp w).le
  mass := by simpa only [E,mul_one] using (E_const (n := 2) p 1)

def increment (w : Bits 2) := A + B * count w

def position (w : Bits m) (j : ℕ) := A*j + B * ones w (2*j)

def drift (p : ℝ) := A + B*(2*p)

theorem pair_mean : (pairLaw hp).mean (increment A B) = drift A B p := by
  change E p (fun w : Bits 2 => A+B*count w) = _
  rw [E_add,E_const,E_mul,Rates.mean]
  norm_num [drift]

theorem pair_variance :
    Barrier.variance (pairLaw hp) (increment A B) = 2 * (B^2 * varBit p) := by
  unfold Barrier.variance
  rw [pair_mean]
  have e : (fun w => (increment A B w-drift A B p)^2) =
      (fun w : Bits 2 => B^2 * (dev p w)^2) := by
    funext w
    simp only [increment,drift,dev,Nat.cast_ofNat]
    ring
  rw [e]
  change E p (fun w : Bits 2 => B^2 * (dev p w)^2) = _
  rw [E_mul,Rates.variance]
  push_cast
  ring

lemma pair_bound {L : ℝ} (h : |A| ≤ L) (h' : |A+2*B| ≤ L) (w : Bits 2) :
    |increment A B w| ≤ L := by
  have hw : (count w:ℝ) ≤ 2 := by exact_mod_cast count_le w
  have hh : 0 ≤ (count w:ℝ) := by positivity
  unfold increment
  rw [abs_le] at h h' ⊢
  rcases le_total B 0 with hs | hs <;> constructor <;> nlinarith

def path (x : ℝ) (n : ℕ) (w : Bits m) :=
  ∀ j : ℕ, 1 ≤ j → j ≤ n → 0 < x + position A B w j

lemma position_cons (w : Bits 2) (v : Bits m) (j : ℕ) (hj : 2*j ≤ m) :
    position A B (Fin.append w v) (j+1) = increment A B w + position A B v j := by
  unfold position increment
  rw [show 2*(j+1)=2+2*j by omega,ones_append_right w v hj]
  push_cast
  ring

lemma path_cons (x : ℝ) (w : Bits 2) (v : Bits m) (hn : 2*n ≤ m) :
    path A B x (n+1) (Fin.append w v) ↔
      0 < x+increment A B w ∧ path A B (x+increment A B w) n v := by
  constructor
  · intro h
    refine ⟨?_,fun j hj hj' => ?_⟩
    · have e := h 1 le_rfl (by omega)
      rw [position_cons A B w v 0 (by omega)] at e
      simpa [position] using e
    · rw [add_assoc,← position_cons A B w v j (by omega)]
      exact h _ (by omega) (by omega)
  rintro ⟨e,f⟩ (_|j) hj hj'
  · omega
  rw [position_cons A B w v j (by omega),← add_assoc]
  cases j
  · simpa [position] using e
  exact f _ (by omega) (by omega)

end

end Collatz.Barrier
