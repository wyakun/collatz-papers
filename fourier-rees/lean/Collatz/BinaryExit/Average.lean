module

public import Collatz.BinaryExit.Uniqueness

/-!
# A finite probability bound at the binary exit
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {p : ℝ} {n u e t i K H z : ℕ} {k X : ℤ}

/-- A rare event on the grid. No conditioning on the history or the
exit time is imposed on the ambient Bernoulli word. -/
def dim (u e : ℕ) (k : ℤ) (t K : ℕ) (x : Bits n) : Prop :=
  (∀ j ≤ t, Visible (grid u e x) k j) ∧
    4*seen (grid u e x) k (t+1+(K+1)) < K

def indicator (u e : ℕ) (k : ℤ) (t K : ℕ) (x : Bits n) : ℝ :=
  if dim u e k t K x then 1 else 0

lemma indicator_nn (u e : ℕ) (k : ℤ) (t K : ℕ) (x : Bits n) :
    0 ≤ indicator u e k t K x := by
  unfold indicator; split <;> norm_num

lemma pointwise (x : Bits (2*(t+1))) (y : Bits n)
    (hx : numerator (3^u) (2^e) k = 4^t*X) (hx' : X ≠ 0)
    (hi : Nat.log 2 (t+2) = i) (hz : (4:ℤ)^(K+1) ∣ X + 3^u*(z:ℤ)) :
    indicator u e k t K (Fin.append x y) ≤
      few z (after y) K (count x) + near X u K i (count x) := by
  have hf := few_nn z (after y) K (count x)
  have hn := near_nn X u K i (count x)
  have hx0 := (origin u e k (Fin.append x y)).trans hx
  rw [indicator]
  split
  · rename_i h
    by_cases ht : Tiny X u K (count x)
    · have hhit := hits_bound y hx0 hx' hz ht
      have hi' := (Nat.mul_le_mul_left 4 hhit).trans_lt h.2
      rw [few,ite_eq_left hi']
      linarith only [hn]
    have hu := limited (Fin.append x y) (by omega) hi h.1 hx0 hx'
    rw [ones_append_left x y le_rfl] at hu
    change Limited X u i (count x) at hu
    rw [near,ite_eq_left (And.intro ht hu)]
    linarith only [hf]
  exact add_nonneg hf hn

def loss (p : ℝ) (t i K : ℕ) :=
  4/3 * (9/10:ℝ)^K + ((4:ℝ)^(K+1) + width K i) / sd p (2*(t+1))

/-- Lemma 4.3. Only the prefix is random. The same suffix is used for
every possible prefix count, with no restriction on its distribution. -/
theorem dim_bound_fixed (hp : Bias p) (y : Bits n)
    (hb : Break (numerator (3^u) (2^e) k) t) (hi : Nat.log 2 (t+2) = i) (K : ℕ) :
    E p (fun x : Bits (2*(t+1)) => indicator u e k t K (Fin.append x y)) ≤
      loss p t i K := by
  obtain ⟨X,hx,hd⟩ := hb.factor
  have hx' : X ≠ 0 := by rintro rfl; exact hd (dvd_zero _)
  obtain ⟨z,hz,hz'⟩ := unit_exists hd u K
  refine (E_mono hp (fun x => pointwise x y hx hx' hi hz')).trans ?_
  rw [E_add,loss,add_div,← add_assoc]
  exact add_le_add (fresh hp hz _ _ _) (near_mean hp _ _ _ _ _)

/-- Average the fixed-suffix bound over the independent remaining letters. -/
theorem dim_bound (hp : Bias p) (ht : 2*(t+1) ≤ n)
    (hb : Break (numerator (3^u) (2^e) k) t) (hi : Nat.log 2 (t+2) = i) (K : ℕ) :
    E p (indicator u e k t K (n:=n)) ≤ loss p t i K := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [E_append,E_swap]
  refine le_trans ?_ (E_const (n:=m) p _).le
  exact E_mono hp (fun y => dim_bound_fixed hp y hb hi K)

end

end Collatz.BinaryExit
