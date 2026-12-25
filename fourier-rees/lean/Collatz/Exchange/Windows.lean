module

public import Collatz.Exchange.Scale

/-!
# The remaining number of ones at both ends of a segment
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

def Cut.part (c : Cut) {n : ℕ} (w : Bits n) := crop (2*c.pairs) w c.start

def Cut.remaining (c : Cut) (s : ℕ) {n : ℕ} (w : Bits n) := s - ones w c.start

/-- Upper budget on entry and lower budget on leaving. -/
def Admissible (p : ℝ) (D b : ℕ) (x : Bits (2*D)) :=
  (b:ℝ) ≤ 8*(p*D)+1 ∧ p*D + count x ≤ b

def Good (p : ℝ) (s r : ℕ) {n : ℕ} (w : Bits n) :=
  ∀ i < r, Admissible p (level n i) ((piece n i).remaining s w) ((piece n i).part w)

variable {n s r i : ℕ} {p : ℝ} {w : Bits n}

lemma part_count {c : Cut} (hc : c.stop ≤ n) (w : Bits n) :
    ones w c.stop = ones w c.start + count (c.part w) :=
  crop_ones w hc le_rfl

lemma quiet_part (h : Row p n s) (hs : 2*2^(r+1) ≤ s) (hi : i < r)
    (hl : quiet p (margin r) s (piece n i).start w)
    (hu : quiet p (margin r) s (piece n i).stop w) :
    Admissible p (level n i) ((piece n i).remaining s w) ((piece n i).part w) := by
  let c := piece n i
  have hl₁ : (c.start:ℝ) + 4*level n i = n := by exact_mod_cast start_piece n i
  have hu₁ : (c.stop:ℝ) + 2*level n i = n := by exact_mod_cast stop_piece n i
  have hu₂ : (ones w c.stop:ℝ) = (ones w c.start:ℝ) + count (c.part w) := by
    exact_mod_cast part_count ((pieces n r).1 i hi) w
  have h₁ : p*c.start+4*(p*level n i)=p*n := by
    linarith only [congrArg (fun x => p*x) hl₁]
  have h₂ : p*c.stop+2*(p*level n i)=p*n := by
    linarith only [congrArg (fun x => p*x) hu₁]
  have hb := h.budget hs hi
  have hn := mul_nonneg h.bias.1.le (Nat.cast_nonneg (α := ℝ) (level n i))
  have ht : p*level n i + (ones w c.start:ℝ) + count (c.part w) ≤ s := by
    linarith only [hb,hu₂,h₂,h.mean,(abs_le.mp hu).2]
  have ha : ones w c.start ≤ s := by
    have h₃ := Nat.cast_nonneg (α := ℝ) (count (c.part w))
    exact_mod_cast (show (ones w c.start:ℝ) ≤ s by linarith)
  unfold Admissible Cut.remaining
  rw [Nat.cast_sub ha]
  exact ⟨by linarith only [hb,h₁,h.mean,(abs_le.mp hl).1,hn],le_sub_iff_add_le.mpr (by rw [add_right_comm]; exact ht)⟩

end

end Collatz.Exchange
