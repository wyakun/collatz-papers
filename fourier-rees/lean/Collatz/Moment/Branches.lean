module

public import Collatz.Moment.Join

/-!
# Selecting a lift by one of V half-open cells
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier Subspace

noncomputable section

namespace Cuts

variable (G : Cuts)

def mark (k j : ℕ) := ((G.A j:ℤ)-2*G.Z k j)*G.V

def tag (k j : ℕ) := G.mark k j / (2*G.A j:ℤ)

lemma tag_range (k j : ℕ) : 0 ≤ G.tag k j ∧ G.tag k j < G.V := by
  have ha := G.a_pos j
  have hv := G.V_pos
  obtain ⟨hl,hr⟩ := G.Z_size k j
  have hp : 0 < 2*(G.A j:ℤ) := by omega
  unfold tag mark
  constructor
  · exact Int.ediv_nonneg (mul_nonneg (by omega) hv.le) hp.le
  rw [Int.ediv_lt_iff_lt_mul hp,mul_comm (G.V:ℤ)]
  exact mul_lt_mul_of_pos_right (by omega) hv

lemma tag_mem (k j : ℕ) : G.tag k j ∈ Ico (0:ℤ) G.V := mem_Ico.mpr (G.tag_range k j)

/-- The V half-open cells for z resolve the V possible lifts of
the shared value at the cut. -/
theorem same_lift {k k' j : ℕ} (hw : G.W k j = G.W k' j)
    (ht : G.tag k j = G.tag k' j) : G.Z k j = G.Z k' j := by
  have h₁ := G.bridge k j
  rw [hw] at h₁
  have hh := dvd_sub h₁ (G.bridge k' j)
  rw [sub_sub_sub_cancel_right,← mul_sub] at hh
  have ha := G.a_pos j
  have hv := G.V_pos
  have hp : 0 < 2*(G.A j:ℤ) := by omega
  have he := same_bin hp (x := G.mark k j) (y := G.mark k' j) ht
  have eq : G.mark k j - G.mark k' j = -2*(G.V*(G.Z k j-G.Z k' j)) := by
    unfold mark
    ring
  rw [eq,abs_mul,abs_neg,abs_of_pos (by decide : (0:ℤ)<2)] at he
  have h₀ := multiple_vanish hh (by omega)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hv.ne')

end Cuts

end

end Collatz.Moment
