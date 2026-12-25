module

public import Collatz.SparseBlocks.Black

/-!
# Room for all future binary tests
-/

@[expose] public section

namespace Collatz.SparseBlocks

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {K N t u e a b : ℕ} {k : ℤ} {y : Bits N}

lemma Trigger.unit (h : Trigger K u e k y t) :
    ¬4 ∣ (grid u e y).num k (t-1) :=
  fun hd => h.no_exit hd h.white

lemma Trigger.tiny (h : Trigger K (u-a) e k y t) (hn : 2*t ≤ N) :
    BinaryExit.Tiny ((grid (u-a) e y).num k (t-1)) (u-ones y (2*(t-1))) K a := by
  let X := (grid (u-a) e y).num k (t-1)
  let v := u-ones y (2*(t-1))
  have hh := h.shrink hn
  change 100000*|X| * 4^(tail K-1) ≤ 3^(u-a-ones y (2*(t-1))) at hh
  rw [show u-a-ones y (2*(t-1)) = v-a by unfold v; omega] at hh
  have hs : a ≤ v := by
    by_contra! he
    have hx : X ≠ 0 := fun heq => h.unit (by change 4 ∣ X; rw [heq]; simp)
    have hb := abs_pos.mpr hx
    rw [Nat.sub_eq_zero_of_le he.le,pow_zero] at hh
    have := one_le_pow₀ (by norm_num : (1:ℤ) ≤ 4) (n:=tail K-1)
    nlinarith only [hh,this,show 1 ≤ |X| by omega]
  have he : (3:ℤ)^(2*K) ≤ 4^(tail K-1) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 3)
      (Nat.le_add_left (2*K) (2*period K))).trans (decay K)
  change 100000*|X| * 3^(a+2*K) ≤ 3^v
  rw [Nat.add_comm a,pow_add,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left he (by positivity : (0:ℤ) ≤ 100000*|X|)).trans hh)
    (by positivity : (0:ℤ) ≤ 3^a)).trans_eq ?_
  rw [← pow_add,Nat.sub_add_cancel hs]

end

end Collatz.SparseBlocks
