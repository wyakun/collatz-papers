module

public import Collatz.Opening.Length

/-!
# Determining the initial credit from a finite prefix
-/

@[expose] public section

namespace Collatz.Opening

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks Sliding
open NearbyTotals (score score_ge score_le score_of bonus)

noncomputable section

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

def Quiet (L : ℕ) (x : Bits N) :=
  ones x (2*(L-tail (index L))) = ones x (2*L)

def Counted (p : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :=
  Active p (index L) ∧ Quiet L x ∧ 4*seen (grid u e x) k (stop L) < index L

def credit (p : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :=
  if Counted p L u e k x then units L else 0

lemma credit_nn (p : ℝ) (L u e : ℕ) (k : ℤ) (x : Bits N) :
    0 ≤ credit p L u e k x := by
  rw [credit]
  split
  · exact (units_pos _).le
  exact le_rfl

theorem Counted.rare (h : Counted p L u e k x) (hf : First (grid u e x) k L) :
    Rare (index L) u e k x L := by
  refine ⟨horizon h.1.1 rfl,fun j hj _ => hf.black j hj,h.2.1,hf.white,?_⟩
  rw [← hf.seen]
  exact h.2.2

lemma first_prefix (L u e : ℕ) (k : ℤ) (a : Bits (2*stop L)) (y : Bits N) :
    First (grid u e (Fin.append a y)) k L ↔ First (grid u e a) k L := by
  have hw (i : ℕ) (hi : i ≤ L) :
      White (grid u e (Fin.append a y)) k i ↔ White (grid u e a) k i := by
    unfold White
    rw [(Watch.prefix_eq u e k a y).white (hi.trans (stop_lt L).le)]
  constructor <;> intro h
  · exact ⟨fun j hj => (hw j hj.le).not.mp (h.black j hj),(hw L le_rfl).mp h.white⟩
  exact ⟨fun j hj => (hw j hj.le).not.mpr (h.black j hj),(hw L le_rfl).mpr h.white⟩

lemma credit_prefix (p : ℝ) (L u e : ℕ) (k : ℤ) (a : Bits (2*stop L)) (y : Bits N) :
    credit p L u e k (Fin.append a y) = credit p L u e k a := by
  have := stop_lt L
  simp only [credit,Counted,Quiet,
    ones_append_left a y (show 2*(L-tail (index L)) ≤ 2*stop L by omega),
    ones_append_left a y (show 2*L ≤ 2*stop L by omega),
    (Watch.prefix_eq u e k a y).seen_eq]
  split <;> rename_i h <;> simp [h]

end

end Collatz.Opening
