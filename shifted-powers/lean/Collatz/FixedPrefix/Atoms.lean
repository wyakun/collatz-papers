module

public import Collatz.FixedPrefix.Words

/-!
# Atom and killed kernel for a freely chosen starting height
-/

@[expose] public section

namespace Collatz.FixedPrefix

open Finset Classical Powers Rates SquareProfile SquareProfile.Condition Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {n m t h L : ℕ}

def tilted (c : Condition) (n m t h : ℕ) :=
  prob (n := t-n) slope (cell c n m t h)

lemma tilted_nonneg (c : Condition) (n m t h : ℕ) : 0 ≤ tilted c n m t h :=
  prob_nonneg slope_bias _

lemma displacement (ht : n ≤ t) (m h : ℕ) :
    finish t h - start n m = (((bar t + h : ℕ):ℝ) - m) - ((t-n:ℕ):ℝ) * slope := by
  rw [finish,start,Nat.cast_sub ht]
  ring

theorem fit (ht : n ≤ t) (m h : ℕ) :
    standard.Compatible (t-n) (finish t h - start n m) := by
  refine ⟨((bar t + h:ℕ):ℤ) - (m:ℤ), ?_⟩
  rw [displacement ht]
  simp [standard]

lemma match_count (ht : n ≤ t) (w : Bits (t-n)) :
    m + count w = bar t + h ↔
      standard.rise (List.ofFn w) = finish t h - start n m := by
  rw [rise_ofFn,displacement ht]
  change _ ↔ (1:ℝ) * (((count w):ℝ) - _ * slope) = _
  rw [one_mul,sub_left_inj,eq_sub_iff_add_eq,add_comm,← Nat.cast_add,Nat.cast_inj]

lemma match_path (w : Bits L) :
    standard.Stays (start n m) (List.ofFn w) ↔ holds safe n m w := by
  rw [holds]
  constructor
  · intro hs i hi
    have he := hs _ _ (List.take_append_drop i (List.ofFn w)).symm
    rw [rise_take standard w i hi] at he
    exact he
  intro he u v huv
  have hu : u.length ≤ L := by
    have hl := congrArg List.length huv
    rw [List.length_append,List.length_ofFn] at hl
    omega
  have hr := rise_take standard w u.length hu
  rw [huv,List.take_left] at hr
  rw [hr]
  exact he _ hu

theorem as_atom (ht : n ≤ t) (m h : ℕ) :
    tilted high n m t h = standard.atom slope (t-n) (finish t h - start n m) := by
  rw [tilted,Line.atom,law_prob]
  apply prob_congr
  intro w
  rw [cell,holds,and_true,match_count ht]

theorem as_bridge (ht : n ≤ t) (m h : ℕ) :
    tilted safe n m t h = standard.kernel slope (t-n) (start n m) (finish t h) := by
  rw [tilted,Line.kernel,law_prob]
  apply prob_congr
  intro w
  rw [cell,match_count ht,match_path,eq_sub_iff_add_eq,add_comm,and_comm]

end

end Collatz.FixedPrefix
