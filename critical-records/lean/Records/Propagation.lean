module

public import Records.Motion
public import Records.RecordFlow
public import Records.WindowSurvival

/-! Stability under adjacent exchanges and the contribution of whole orbits excluded by the global lower barrier. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
open Collatz.Bridge (decay decay_pos)
variable {i n S : ℕ} {x y : Bits S} {t B : ℝ} {J : MatchingAt} {cs : List Cut}

lemma input_step (x : Bits S) (hi : i < S) :
    (ones x (i+1):ℝ) = ones x i + input x i := by
  rw [ones_succ x hi,input,dite_eq_left hi,Nat.cast_add]

lemma input_binary (x : Bits S) (hi : i < S) : input x i = 0 ∨ input x i = 1 := by
  rw [input,dite_eq_left hi]
  cases x ⟨i,hi⟩ <;> norm_num

lemma moves.level_le (h : moves x y) (hi : i ≤ S) :
    level x i ≤ level y i + 1 := by
  change height slope 1 x i ≤ height slope 1 y i + 1
  unfold height
  rcases h i hi with he|⟨hp,_,he,_⟩
  · rw [he]; linarith
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  change ones x j = ones y j at he
  simp only [Nat.succ_eq_add_one]
  rw [input_step x hi,input_step y hi,he]
  linarith [(input_bounds x j).2,(input_bounds y j).1]

lemma moves.flow_complete (h : moves x y) (hi : i ≤ S)
    (he : ones x i = ones y i) : flow 0 x i ≤ 2*flow (1/8) y i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => norm_num [flow]
    | succ i =>
      have hh : (ones x (i+1):ℝ) = ones y (i+1) := by exact_mod_cast he
      rw [input_step x hi,input_step y hi] at hh
      rcases h i (by omega) with ha|⟨hp,_,ha,_⟩
      · rw [ha] at hh
        have hu : input x i = input y i := by linarith
        have hv := ih i (by omega) (by omega) ha
        rw [flow,flow,hu]
        have hw := (input_bounds y i).1
        linarith only [hw,hv,mul_le_mul_of_nonneg_left hv hw]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      change ones x k = ones y k at ha
      simp only [Nat.succ_eq_add_one] at hh ⊢
      rw [input_step x (by omega),input_step y (by omega),ha] at hh
      have hv := ih k (by omega) (by omega) ha
      rw [flow,flow,flow,flow]
      rcases input_binary x (by omega : k<S) with hx|hx <;>
        rcases input_binary y (by omega : k<S) with hy|hy <;>
        rcases input_binary x (by omega : k+1<S) with hu|hu <;>
        rcases input_binary y (by omega : k+1<S) with hz|hz <;>
        rw [hx,hy,hu,hz] at hh ⊢ <;> linarith only [hv,hh]

lemma moves.live (h : moves x y) (hx : B2.live (1/4) 0 x) : B2.live (1/16) (1/8) y := by
  intro i hi he
  rcases h i he with ha|⟨_,_,ha,_⟩
  · linarith [h.flow_complete he ha,hx i hi he]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hb : 1/8 ≤ flow (1/8) y k := by
    by_cases hk : k = 0
    · rw [hk,flow]
    linarith [h.flow_complete (show k ≤ S by omega) ha,hx k (by omega) (by omega)]
  have ht := (input_bounds y k).1
  rw [flow]
  nlinarith

end
end Collatz.B2
