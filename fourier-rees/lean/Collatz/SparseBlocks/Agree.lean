module

public import Collatz.SparseBlocks.Shrink

/-!
# Bad neighboring totals have the same first white time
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

variable {K N t s u e a b : ℕ} {k : ℤ} {y : Bits N}

lemma Trigger.force (h : Trigger K (u-a) e k y t)
    (hn : 2*(tail K+span K) ≤ N) (hab : a ≤ b+2*period K) (hba : b ≤ a+2*period K)
    (hb : ∀ j < t, ¬White (grid (u-b) e y) k j) :
    White (grid (u-b) e y) k t := by
  have h' : Dark K (u-b) e k y t := ⟨h.start,h.stop,hb,h.zero⟩
  have ht := h.stop
  have he := common_num h.toDark h' (by omega) hab hba
  exact h'.exit (by omega) (he ▸ h.unit)

theorem Trigger.neighbor (h : Trigger K (u-a) e k y t)
    (hn : 2*(tail K+span K) ≤ N) (hab : a ≤ b+2*period K) (hba : b ≤ a+2*period K) :
    Good K (u-b) e k y := by
  by_contra hh
  unfold Good at hh
  push Not at hh
  exact hh _ h.stop (h.force hn hab hba (fun j hj => hh j (hj.trans h.stop)))

theorem Trigger.same_time (h : Trigger K (u-a) e k y t)
    (h' : Trigger K (u-b) e k y s)
    (hn : 2*(tail K+span K) ≤ N) (hab : a ≤ b+2*period K) (hba : b ≤ a+2*period K) :
    t = s := by
  rcases lt_trichotomy t s with hl|hl|hl
  · exact (h'.black t hl (h.force hn hab hba (fun j hj => h'.black j (hj.trans hl)))).elim
  · exact hl
  exact (h.black s hl (h'.force hn hba hab (fun j hj => h.black j (hj.trans hl)))).elim

end

end Collatz.SparseBlocks
