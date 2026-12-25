module

public import Collatz.Exchange.SparseLengths

/-!
# Elementary separation in every short interval
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Fourier Precision
open Collatz.Subspace

lemma growth (g : Grid) (hg : ∀ i, g.gain i = 4) (j : ℕ) :
    g.growth j = (2:ℤ)^(2*j) := by
  induction j with
  | zero => simp [Grid.growth]
  | succ j ih =>
    rw [Grid.growth,ih,Nat.mul_succ,pow_add]
    exact congrArg (fun z => (2:ℤ)^(2*j)*z) (hg j)

variable {s r h e D b : ℕ} {p v : ℝ} {x : Bits (2*D)}

theorem adequate (g : Range p v s r D h e) (hp : p ≤ 1/2000) (hx : Admissible p D b x)
    {i : ℕ} (hi : i < copies p) :
    RunCost.Enough (RunCost.segment (grid (b+h) e x) (i*length p D)) (band (cutoff v s))
      (length p D/2) (length p D) := by
  let L := length p D
  have hu : i*L+L ≤ D/3 := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right L hi).trans (copies_fit g hp)
  have hj : i*L+L/2 ≤ D := by omega
  constructor
  · exact fun k hk => ⟨(narrow_band v s k hk).1,lower_modulus g hx hk hj⟩
  change (3:ℤ)^height (b+h) x (i*L+L/2) <
    (RunCost.segment (RunCost.segment (grid (b+h) e x) (i*L)) (L/2)).growth (L-1-L/2)
  rw [growth _ (fun j => gain x (b+h) e (i*L+(L/2+j)))]
  have ht : 2*height (b+h) x (i*L+L/2) < 2*(L-1-L/2) := by
    have hb := (g.heights hx hj).2
    have hc : 20*(p*D) < 2*((L-1-L/2:ℕ):ℝ) := length_cost g
    exact_mod_cast (show 2*(height (b+h) x (i*L+L/2):ℝ) <
      2*((L-1-L/2:ℕ):ℝ) by linarith)
  refine (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3)
    (by decide : (3:ℤ) ≤ 2^2) _).trans_lt ?_
  rw [← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) ht

end

end Collatz.Exchange
