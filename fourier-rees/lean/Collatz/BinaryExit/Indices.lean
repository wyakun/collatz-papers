module

public import Collatz.BinaryExit.Scale

/-!
# The dyadic expectation on the divisibility branch
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {p d β : ℝ} {H n : ℕ}

lemma on_compact (hd : 0 < d) (hp : d ≤ p) (hp' : p ≤ 1-d) (t : ℕ) :
    d^2 ≤ √((t:ℝ)+2) * varBit p := by
  have hv : d^2 ≤ varBit p := by
    rw [sq,varBit]
    exact mul_le_mul hp (by linarith) hd.le (hd.le.trans hp)
  exact hv.trans (le_mul_of_one_le_left ((sq_nonneg d).trans hv)
    (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) t])))

theorem lost_bound (hd : 0 < d) (hp : d ≤ p) (hp' : p ≤ 1-d) (hβ : 0 < β)
    (hn : 6*H ≤ n) (u e : ℕ) (k : ℤ) (i : ℕ) :
    E p (fun x : Bits n => lost β H i k (grid u e x)) ≤
      factor d * (9/10:ℝ)^testLength i + exp (-(β/4)*testLength i) := by
  have hb : Bias p := ⟨hd.trans_le hp,by linarith⟩
  by_cases hh : ∃ t, Break (numerator (3^u) (2^e) k) t ∧
      t+1 < 2*H ∧ Nat.log 2 (t+2) = i
  · obtain ⟨t,ht,hs,hi⟩ := hh
    have hl := dim_decay (n:=n) hb hd ht (by omega) hi (on_compact hd hp hp' t)
    have hK : testLength i ≤ i := Nat.div_le_self _ _
    refine le_trans (E_mono hb (fun x => loss_point hβ hn x ht hK)) ?_
    rw [E_add,E_const]
    exact add_le_add_left hl _
  have hz (x : Bits n) : lost β H i k (grid u e x) = 0 := by
    rw [lost]
    split
    · rfl
    rename_i hnd
    rw [origin] at hnd
    rw [oneScale]
    split
    · rename_i hc
      obtain ⟨t,he,ht,_⟩ := at_cut x hn hc.1 hnd
      rw [he] at hc
      exact (hh ⟨t,ht,hc⟩).elim
    rfl
  simp only [hz,E_const]
  have := factor_pos hd
  positivity

end

end Collatz.BinaryExit
