module

public import Histories.Detector
public import Histories.Groups

/-! Summing the rational test and its complement off the fixed row recovers the two parts of the excess separately. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

def restrictedBoard (n : ℕ) (P : ℕ → Prop) :=
  ∑ y ∈ rows n, if P y then inc n y else 0

def mask (P : ℕ → Prop) (f : ℕ → ℝ) (z : ℕ) := if P z then f z else 0

lemma masked_board (n : ℕ) (P : ℕ → Prop) :
    restrictedBoard n P = ∑' z, mask (fun z => P (U^[n] z)) (mass n) z := by
  rw [restrictedBoard,tsum_eq_sum (s := labels n)]
  · calc
      _ = ∑ y ∈ active n, if P y then inc n y else 0 := by
        rw [active,sum_filter]
        apply sum_congr rfl
        intro y hy
        by_cases h : 0 < inc n y
        · rw [ite_eq_left h]
        have he := le_antisymm (not_lt.mp h) (inc_nn (mem_rows.mp hy).2 n)
        simp [he]
      _ = _ := by
        rw [reindex]
        apply sum_congr rfl
        intro z hz
        simp only [mask,mass_eq hz,(mem_labels.mp hz).1.score_eq]
  intro z hz
  simp [mask,mass_out hz]

lemma mask_by_name (P : ℕ → Prop) (h : ∀ z, Permanent z → (P (name z) ↔ P z)) :
    ∑' z, mask P atom z = ∑' y, mask P named y := by
  have hn : ∀ z, 0 ≤ mask P atom z := by
    intro z
    unfold mask
    split <;> simp [atom_nn]
  have hs := Summable.of_nonneg_of_le hn (fun z => show mask P atom z ≤ atom z by
    unfold mask; split <;> simp [atom_nn]) atom_summable
  rw [← (grouped_sum hn hs name).2]
  apply tsum_congr
  intro y
  unfold grouped
  by_cases hy : P y
  · conv_rhs => unfold mask
    rw [ite_eq_left hy]
    apply tsum_congr
    intro z
    by_cases hz : Permanent z
    · by_cases he : y = name z
      · subst y; simp [put,mask,(h z hz).mp hy]
      simp [put,he]
    simp [put,mask,atom_zero hz]
  conv_rhs => unfold mask
  rw [ite_eq_right hy]
  refine (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_).trans (by simp)
  intro z
  by_cases hz : Permanent z
  · by_cases he : y = name z
    · subst y
      have h' : ¬P z := mt (h z hz).mpr hy
      simp [put,mask,h']
    simp [put,he]
  simp [put,mask,atom_zero hz]

theorem restricted_limit (P : ℕ → ℕ → Prop) (Q : ℕ → Prop)
    (h : ∀ z, Permanent z → (Q (name z) ↔ Q z))
    (hg : ∀ z, Permanent z → ∀ᶠ n in atTop, P n (U^[n] z) ↔ Q z) :
    Tendsto (fun n => restrictedBoard n (P n)) atTop (𝓝 (∑' y, mask Q named y)) := by
  rw [← mask_by_name Q h]
  simp only [masked_board]
  apply tendsto_tsum_of_dominated_convergence envelope_summable
  · intro z
    apply Tendsto.congr' _ tendsto_const_nhds
    by_cases hz : Permanent z
    · filter_upwards [hg z hz,stable_mass z] with n hn hm
      simp only [mask,hn,hm]
    filter_upwards [vanishes hz] with n hn
    simp [mask,hn,atom_zero hz]
  apply Eventually.of_forall
  intro n z
  unfold mask
  split
  · rw [Real.norm_of_nonneg (mass_nn n z)]
    exact mass_envelope _ _
  rw [norm_zero]
  exact (atom_nn z).trans (atom_envelope z)

lemma named_trivial (hz : Permanent z) : name z = 1 ↔ z = 1 := by
  rw [← name_one, name_eq hz.odd (by decide),name_one]
  constructor
  · rintro ⟨n,k,he⟩
    rw [fixed] at he
    exact permanent_hits_one hz he
  intro e
  subst z
  exact Meets.refl _

lemma named_cyclic (hz : Permanent z) : Cyclic (name z) ↔ Cyclic z :=
  ⟨fun hc => hc.transfer (name_spec hz.odd).1.symm,fun hc => hc.transfer (name_spec hz.odd).1⟩

lemma endpoint_trivial (hz : Permanent z) (n : ℕ) : U^[n] z = 1 ↔ z = 1 :=
  ⟨permanent_hits_one hz,fun h => by rw [h,fixed]⟩

theorem periodic_separation :
    Tendsto (fun n => restrictedBoard n (fun y => y ≠ 1 ∧ Detected n y))
      atTop (𝓝 cycleTotal) := by
  have ht : cycleTotal = ∑' y, mask (fun z => z ≠ 1 ∧ Cyclic z) named y := by
    unfold cycleTotal
    apply tsum_congr
    intro y
    by_cases h : y ≠ 1 ∧ Cyclic y <;> simp only [cycleTerm,mask,h,ite_false]
  rw [ht]
  apply restricted_limit (fun n y => y ≠ 1 ∧ Detected n y) (fun z => z ≠ 1 ∧ Cyclic z)
  · intro z hz
    simp only [ne_eq,named_trivial hz,named_cyclic hz]
  intro z hz
  filter_upwards [test_correct hz.odd] with n hn
  simp only [ne_eq,endpoint_trivial hz,hn]

theorem escape_separation :
    Tendsto (fun n => restrictedBoard n (fun y => y ≠ 1 ∧ ¬Detected n y))
      atTop (𝓝 escapeTotal) := by
  apply restricted_limit _ Escapes
  · intro z hz
    rw [← not_iff_not,not_escape_iff,not_escape_iff,named_cyclic hz]
  intro z hz
  filter_upwards [test_correct hz.odd] with n hn
  have hh : Escapes z → z ≠ 1 := by
    rintro he rfl
    exact Returns.not_escape (x := 1) (m := 0) (r := 1) ⟨one_pos,U_one⟩ he
  simp only [ne_eq,endpoint_trivial hz,hn,← not_escape_iff,not_not]
  exact ⟨And.right,fun h => ⟨hh h,h⟩⟩

end
end Collatz.Histories
