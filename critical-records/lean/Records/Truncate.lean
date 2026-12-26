module

public import Records.Boundary

/-! A deterministic truncation estimate in the original units of the boundary test. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
variable {p J m S : ℕ} {x : Bits S} {B U ε : ℝ}

lemma gain_log (x : Bits S) : exp (walk x S) = gain x := by
  rw [walk,exp_sub,exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3),
    exp_log (by norm_num : (0:ℝ)<2)]
  rfl

lemma term_log (x : Bits S) (i : ℕ) :
    term x S i = input x i / 3 * (gain x * exp (-walk x i)) := by
  rw [term,← gain_log,walk_eq,walk_eq,← exp_add]
  unfold level
  congr 2
  ring

lemma truncation (h : barriers m J B U x) (hj : J ≤ m) (hε : S*exp (-U)/3 ≤ ε) :
    flow 0 x S ≤ boundary m x + ε*gain x := by
  let c := exp (-U)/3 * gain x
  have hg := gain_pos x
  have hc : 0 ≤ c := by unfold c; positivity
  have he (i : ℕ) (hi : i ∈ range S) :
      term x S i ≤ (if ones x i < m ∨ count x-m ≤ ones x i then term x S i else 0) + c := by
    split
    · exact le_add_of_nonneg_right hc
    rename_i hm
    have hi' := mem_range.mp hi
    rw [zero_add,term_log]
    rcases input_binary x hi' with ht|ht
    · simpa [ht] using hc
    have hu := (h i hi'.le (Or.inr ht)).2 (by omega) (by omega)
    rw [ht]
    unfold c
    have hh := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hu)) hg.le
    linarith only [hh]
  rw [flow_expansion x le_rfl,mul_zero,zero_add]
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  apply add_le_add le_rfl
  unfold c
  linarith only [mul_le_mul_of_nonneg_right hε hg.le]

lemma reserve_transport {y : Bits S} (h : reserves p m x)
    (hf : front p x = front p y) (he : ending p x = ending p y) :
    reserves p m y := by
  refine ⟨h.1,?_,by rw [← he]; exact h.2.2⟩
  rw [← front_count h.1,← hf,front_count h.1]
  exact h.2.1

lemma begins {n : ℕ} {t : ℝ} {y : Bits S} (hp : p ≤ S) (hp' : 0 < p)
    (h : actual n t x) (hf : front p x = front p y) : ∃ Y, reads y Y := by
  have hi := hp'.trans_le hp
  apply reads_exists hi
  rw [← front_eq hp hf hp']
  obtain ⟨_,X,⟨rfl,hX⟩,_⟩ := h
  simp [bits,hX.start_odd]

end
end Collatz.B2
