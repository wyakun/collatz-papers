module

public import Records.Global
public import Records.Middle

/-! Eliminating both barrier failures from the untested orbit error. No invariance of the boundary tests is postulated. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
open Collatz.Bridge (decay decay_pos)
variable {S n m p J : ℕ} {cs : List Cut} {t B U ε : ℝ} {M : MatchingAt}

lemma remaining_count (z : Bits S) {i : ℕ} (hi : i ≤ S) :
    count z ≤ ones z i + (S-i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨u,v,rfl⟩ := unpack z
  rw [count_append,ones_append_left _ _ le_rfl,Nat.add_sub_cancel_left]
  exact Nat.add_le_add_left (count_le v) _

lemma barrier_of (g : Layout S cs) (hv : Valid M) (hm : m ≤ n) {x : Bits S}
    (hx : otherMiss g M n t B (screen n p m J t B U ε) x)
    (he : ¬middle (B/log 3) (U/log 3+1) (n-S*slope) J m x) {z : Bits S}
    (hz : g.same M x z) : barriers m J B U z := by
  by_contra hb
  apply he
  have hl : 0 < log 3 := log_pos (by norm_num)
  have ha : Above slope 1 (B/log 3) x := by
    intro i hi
    have h₁ := hx.2 x ((g.same_equiv M).refl x)
    have h₂ : -B ≤ walk x i := le_of_not_gt (fun h => h₁ ⟨i,hi,h⟩)
    rw [walk_eq] at h₂
    have h₃ := (div_le_iff₀ hl).mpr h₂
    rw [neg_div] at h₃
    change 0 ≤ B/log 3 + height slope 1 x i
    linarith only [h₃]
  refine ⟨ha,by rw [level_last,hx.1.2.1],?_⟩
  have h₀ := hx.2 z hz
  have hc := (g.same_data hz).1.symm.trans hx.1.2.1
  unfold barriers at hb
  push Not at hb
  obtain ⟨i,hi,_,hf⟩ := hb
  have h₁ : -B ≤ walk z i := le_of_not_gt (fun h => h₀ ⟨i,hi,h⟩)
  specialize hf h₁
  obtain ⟨hj,hk,hu⟩ := hf
  have h₂ : level z i < U/log 3 := by
    rw [walk_eq] at hu
    exact (lt_div_iff₀ hl).mpr hu
  exact ⟨i,hi,hj.trans (ones_le z hi),by have := remaining_count z hi; omega,
    ((g.moves hv hz).level_le hi).trans (by linarith)⟩

def middlePrice (S n J m : ℕ) (B U : ℝ) :=
  (S+1:ℝ) * middleCost (B/log 3) (U/log 3+1) (n-S*slope) * decay J * decay m

end
end Collatz.B2
