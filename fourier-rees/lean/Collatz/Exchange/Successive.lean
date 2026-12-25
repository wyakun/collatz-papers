module

public import Collatz.Exchange.Interior
public import Collatz.Fourier.Ordered

/-!
# Using the block law at successive cuts

The observed label is the cell of the actual word. Every fixed history
can change the exterior value, with no restriction on its size.
The block length, count, local exponents and width are fixed here.
-/

@[expose] public section

namespace Collatz.Exchange.Successive

open Finset Fourier Fourier.Ordered Matching Matching.Fibres
open BlockLaw Rees GapLaw Precision

noncomputable section

variable {α : Type} [DecidableEq α] {s d h p : ℕ} {v w : ℝ}
    {g : Word → α} {e : Cell s d g → ℝ}

def cells (hs : 0 < s) (ht : s ≤ d) (g : Word → α) : Sample (Cell s d g) where
  labels := univ
  w := mass g
  nonneg := fun t _ => mass_nonneg g t
  mass := mass_one hs ht g

def observe (hs : 0 < s) (ht : s ≤ d) (g : Word → α) (W : Word) : Cell s d g :=
  if hw : W ∈ words s d then ⟨g W,mem_image_of_mem g hw⟩
  else ⟨g (range s),mem_image_of_mem g (good.mpr ⟨range_mono ht,card_range _,mem_range.mpr hs⟩)⟩

/-- Reading a cell and then a conditional word reproduces the original
word and its observation. This identity can be used one stage at a time. -/
theorem disintegrate (hs : 0 < s) (ht : s ≤ d) (g : Word → α)
    (f : Cell s d g → Word → ℝ) :
    (cells hs ht g).mean (fun t => (law g t).mean (f t)) =
      (sample hs ht).mean (fun W => f (observe hs ht g W) W) := by
  rw [← average hs ht g (fun W => f (observe hs ht g W) W)]
  apply sum_congr rfl
  intro t _
  congr 1
  apply sum_congr rfl
  intro W hw
  have hh : observe hs ht g W = t := by
    rw [observe,dite_eq_left (Fibres.mem hw)]
    exact Subtype.ext (mem_filter.mp hw).2
  simp only [hh]

/-- Coordinates of an internal block with a possibly history-dependent
exterior contribution C. The endpoint rule here is left closed, right open. -/
def event (s d a c h u p : ℕ) (C : List Word → ℕ) (z w : ℝ)
    (hist : List Word) (W : Word) : Prop :=
  let y := Interior.angle (a+s+c+h) (u+d+p)
    (C hist + N u * M c * (schedule d W).B s)
  z ≤ y ∧ y < z+w

theorem control (hs : 0 < s) (a c u : ℕ) (C : List Word → ℕ)
    (hw : ∀ t, Windows (law g t) d s (a+h) p v (e t))
    {z : ℝ} (hz : 0 ≤ z) (hl : 1 / radius v d ≤ w) (hu : z+w ≤ 1)
    (t : Cell s d g) (hist : List Word) :
    |(law g t).prob (event s d a c h u p C z w hist) - w| ≤ w * e t := by
  apply hw t _ (left_near hs d (a+h) p) z w (Interior.angle (a+s+c+h) (u+d+p) (C hist))
    hz hl hu
  · intro W hW ha hb
    simp only [event,Interior.block hs (terminal (Fibres.mem hW))]
    exact ⟨ha.le,hb⟩
  · intro W hW he
    simp only [event,Interior.block hs (terminal (Fibres.mem hW))] at he
    exact ⟨he.1,he.2.le⟩

def stage (hs : 0 < s) (ht : s ≤ d) (a c u : ℕ) (C : List Word → ℕ)
    (he : ∀ t, 0 ≤ e t) (hw : ∀ t, Windows (law g t) d s (a+h) p v (e t))
    {z : ℝ} (hz : 0 ≤ z) (hl : 1 / radius v d ≤ w) (hu : z+w ≤ 1) : Stage Word where
  Obs := Cell s d g
  outer := cells hs ht g
  inner := law g
  err := e
  nn := he
  width := w
  pos := (one_div_pos.mpr (radius_pos v d)).trans_le hl
  test := event s d a c h u p C z w
  control := control hs a c u C hw hz hl hu

/-- The mean in the ordered product bound is exactly the mean in the
conditional block estimate. -/
theorem stage_mean (hs : 0 < s) (ht : s ≤ d) (a c u : ℕ) (C : List Word → ℕ)
    (he : ∀ t, 0 ≤ e t) (hw : ∀ t, Windows (law g t) d s (a+h) p v (e t))
    {z : ℝ} (hz : 0 ≤ z) (hl : 1 / radius v d ≤ w) (hu : z+w ≤ 1) :
    let b := stage hs ht a c u C he hw hz hl hu
    b.outer.mean b.err = ∑ t, mass g t * e t := rfl

end

end Collatz.Exchange.Successive
