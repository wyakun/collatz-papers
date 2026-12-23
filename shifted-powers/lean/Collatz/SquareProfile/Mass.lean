module

public import Collatz.SquareProfile.Weighted
public import Collatz.Bridge.Uniform

/-!
# The suffix law as an unrestricted atom or a strictly positive bridge
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates Collatz.Bridge Real Filter Topology

noncomputable section

variable {t k h : ℕ}

lemma displacement (hf : 2*k + zeros 2 + free 2 k t = t) (h : ℕ) :
    finish t h - launch 2 k =
      (((bar t + h : ℕ):ℝ) - ((2*k : ℕ):ℝ)) - (free 2 k t:ℝ) * slope := by
  have ht := congrArg (fun i : ℕ => (i:ℝ)) hf
  unfold launch finish
  push_cast at ht ⊢
  rw [← ht]
  ring

theorem compatible (hf : 2*k + zeros 2 + free 2 k t = t) (h : ℕ) :
    standard.Compatible (free 2 k t) (finish t h - launch 2 k) := by
  refine ⟨((bar t + h:ℕ):ℤ) - ((2*k:ℕ):ℤ), ?_⟩
  rw [displacement hf]
  simp [standard]

lemma meet_iff (hf : 2*k + zeros 2 + free 2 k t = t)
    (w : Bits (free 2 k t)) :
    2*k + count w = bar t + h ↔
      standard.rise (List.ofFn w) = finish t h - launch 2 k := by
  rw [rise_ofFn,displacement hf]
  change _ ↔ (1:ℝ) * (((count w):ℝ) - _ * slope) = _
  rw [one_mul,sub_left_inj,eq_sub_iff_add_eq,add_comm,← Nat.cast_add,Nat.cast_inj]

lemma stays_iff (w : Bits (free 2 k t)) :
    standard.Stays (launch 2 k) (List.ofFn w) ↔
      ∀ i, i ≤ free 2 k t → 0 < launch 2 k + height slope 1 w i := by
  constructor
  · intro hs i hi
    have he := hs _ _ (List.take_append_drop i (List.ofFn w)).symm
    rw [rise_take standard w i hi] at he
    exact he
  intro he u v huv
  have hu : u.length ≤ free 2 k t := by
    have hl := congrArg List.length huv
    rw [List.length_append,List.length_ofFn] at hl
    omega
  have hr := rise_take standard w u.length hu
  rw [huv,List.take_left] at hr
  rw [hr]
  exact he _ hu

theorem high_atom (hf : 2*k + zeros 2 + free 2 k t = t) (h : ℕ) :
    mass slope 2 k t h High =
      standard.atom slope (free 2 k t) (finish t h - launch 2 k) := by
  rw [mass,Line.atom,law_prob]
  apply prob_congr
  intro w
  rw [Slice,high_iff,count_pattern hf,← meet_iff hf]
  omega

theorem safe_kernel (hf : 2*k + zeros 2 + free 2 k t = t) (h : ℕ) :
    mass slope 2 k t h Safe =
      standard.kernel slope (free 2 k t) (launch 2 k) (finish t h) := by
  rw [mass,Line.kernel,law_prob]
  apply prob_congr
  intro w
  rw [Slice,safe_suffix hf,meet_iff hf,stays_iff,eq_sub_iff_add_eq,add_comm,and_comm]

end

end Collatz.SquareProfile
