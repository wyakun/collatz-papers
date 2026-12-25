module

public import Collatz.Watch.Length

/-!
# Visible integral parts before the first white point
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

/-- Integral part of the initial real representative at a later
position after scaling. Relevant only when the reconstruction is exact. -/
def lift (g : Grid) (k : ℤ) (i : ℕ) : ℤ :=
  (g.num k 0 / 4^i - g.num k i) / g.A i

def Visible (g : Grid) (k : ℤ) (i : ℕ) :=
  g.num k 0 = 4^i * (g.num k i + g.A i * lift g k i) ∧
  |lift g k i| ≤ (i:ℤ)+1

def White (g : Grid) (k : ℤ) (i : ℕ) := whiteAt g δ k i = true

variable {g : Grid} {k : ℤ} {n i : ℕ}

lemma visible_of_eq {a : ℤ} (he : g.num k 0 = 4^i*(g.num k i+g.A i*a))
    (ha : |a| ≤ (i:ℤ)+1) : Visible g k i := by
  have hl : lift g k i = a := by
    rw [lift,Int.ediv_eq_of_eq_mul_right (by positivity) he,add_sub_cancel_left]
    exact Int.ediv_eq_of_eq_mul_right (g.powers i i).pos.1.ne' rfl
  rwa [Visible,hl,and_iff_left ha]

lemma first_black (hv : Valid n (whiteAt g δ k) (g.carry k))
    (hg : ∀ j < n, g.gain j = 4) (hi : i < n)
    (hb : ∀ j ≤ i, ¬White g k j) :
    g.num k 0 = 4^i*g.num k i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hw (j : ℕ) (hj : j ≤ i+1) : whiteAt g δ k j = false := by
      simpa [White] using hb j hj
    have he := g.carry_eq k i
    rw [hg i (by omega),hv.black i hi (hw i (by omega)) (hw _ le_rfl),mul_zero] at he
    rw [ih (by omega) (fun j hj => hb j (by omega)),pow_succ,mul_assoc]
    exact congrArg (fun z : ℤ => 4^i*z) (by omega)

lemma visible_black (hv : Valid n (whiteAt g δ k) (g.carry k))
    (hg : ∀ j < n, g.gain j = 4) (hi : i < n) (hb : ∀ j ≤ i, ¬White g k j) :
    Visible g k i :=
  visible_of_eq (a := 0) (by simpa using first_black hv hg hi hb) (by simp; omega)

end

end Collatz.Watch
