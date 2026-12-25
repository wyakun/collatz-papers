module

public import Collatz.Exchange.FreeBlock
public import Collatz.Exchange.Successive

/-!
# Ordered tests on blocks with arbitrary leading zeros

The observation can be a function of the original one-based positions.
The inserted position is absent from both the tested numerator and the
number of ones in the ambient word.
-/

@[expose] public section

namespace Collatz.Exchange.FreeWord

open Finset Fourier Fourier.Ordered Matching Matching.Fibres GapLaw Rees

noncomputable section

variable {α : Type} [DecidableEq α] {s d h p : ℕ} {v w q : ℝ}
    {g : Word → α} {e : Cell (s+1) (d+1) g → ℝ}

omit [DecidableEq α] in
theorem stable_removed {J : Finset ℕ} (hm : DisjointPairs (d+1) J)
    (hg : Stable J g) : Stable J (fun W => g (W.erase 0)) := by
  intro j hj W
  simp only [erase_turn (hm.1 j hj).1,hg j hj]

def event (s d a c h u p : ℕ) (C : List Word → ℕ) (z w : ℝ)
    (hist : List Word) (W : Word) : Prop :=
  let y := Interior.angle (a+s+c+h) (u+d+p)
    (C hist + N u * M c * (localWord d W).B s)
  z ≤ y ∧ y < z+w

theorem control (hs : 0 < s) (a c u : ℕ) (C : List Word → ℕ)
    (hw : ∀ t, Controls (law g t) d s (a+h) p q v (e t))
    {z : ℝ} (hz : 0 ≤ z) (hl : 1 / radius v d ≤ w) (hu : z+w ≤ 1)
    (t : Cell (s+1) (d+1) g) (hist : List Word) :
    |(law g t).prob (event s d a c h u p C z w hist) - w| ≤ w * e t := by
  have hx := hw t (fun W => (localWord d W).X s (a+h) p) (by
    intro W _
    rw [sub_self,abs_zero]
    positivity)
  apply hx.2 z w (Interior.angle (a+s+c+h) (u+d+p) (C hist)) hz hl hu
  · intro W hW ha hb
    simp only [event,Interior.block hs (local_end (Fibres.mem hW))]
    exact ⟨ha.le,hb⟩
  · intro W hW he
    simp only [event,Interior.block hs (local_end (Fibres.mem hW))] at he
    exact ⟨he.1,he.2.le⟩

def stage (hs : 0 < s) (ht : s ≤ d) (a c u : ℕ) (C : List Word → ℕ)
    (he : ∀ t, 0 ≤ e t) (hw : ∀ t, Controls (law g t) d s (a+h) p q v (e t))
    {z : ℝ} (hz : 0 ≤ z) (hl : 1 / radius v d ≤ w) (hu : z+w ≤ 1) : Stage Word where
  Obs := Cell (s+1) (d+1) g
  outer := Successive.cells (Nat.succ_pos s) (Nat.succ_le_succ ht) g
  inner := law g
  err := e
  nn := he
  width := w
  pos := (one_div_pos.mpr (radius_pos v d)).trans_le hl
  test := event s d a c h u p C z w
  control := control hs a c u C hw hz hl hu

theorem stage_mean (hs : 0 < s) (ht : s ≤ d) (a c u : ℕ) (C : List Word → ℕ)
    (he : ∀ t, 0 ≤ e t) (hw : ∀ t, Controls (law g t) d s (a+h) p q v (e t))
    {z : ℝ} (hz : 0 ≤ z) (hl : 1 / radius v d ≤ w) (hu : z+w ≤ 1) :
    let b := stage hs ht a c u C he hw hz hl hu
    b.outer.mean b.err = ∑ t, mass g t * e t := rfl

end

end Collatz.Exchange.FreeWord
