module

public import Histories.Names

/-! Summing phase masses. In escaping components the sum is an unordered sum over all integers. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def band (i : ℤ) (m : ℕ) := (range m).image fun k : ℕ => i+(k:ℤ)

lemma band_sum (x : ℕ) (i : ℤ) (m : ℕ) :
    ∑ j ∈ band i m, share x j = floorAt x (i+m)-floorAt x i := by
  rw [band,sum_image,interval_sum]
  intro a _ b _ he
  simp at he
  exact he

lemma in_band (S : Finset ℤ) : ∃ m : ℕ, S ⊆ band (-m) (2*m+1) := by
  apply Eventually.exists (f := atTop)
  have h : ∀ᶠ m : ℕ in atTop, ∀ i ∈ S, i ∈ band (-(m:ℤ)) (2*m+1) := by
    apply (eventually_all_finset _).mpr
    intro i _
    filter_upwards [eventually_ge_atTop i.natAbs] with m hm
    exact mem_image.mpr ⟨(i+m).toNat,mem_range.mpr (by omega),by omega⟩
  exact h.mono fun _ hm _ => hm _

theorem escape_series (hx : x%2=1) (he : Escapes x) :
    HasSum (share x) (component x) := by
  have hu : ∀ S : Finset ℤ, ∑ j ∈ S, share x j ≤ component x := by
    intro S
    obtain ⟨m,hm⟩ := in_band S
    apply (sum_le_sum_of_subset_of_nonneg hm (fun j _ _ => share_nn hx j)).trans
    rw [band_sum]
    apply interval_lower hx
    intro a b z _ _ ha hb
    have := he.single ha hb
    omega
  have hs := summable_of_sum_le (f := share x) (fun i => share_nn hx i) hu
  have hl : component x ≤ ∑' i, share x i := by
    apply (part_sum x).tsum_le_of_sum_le
    intro S
    obtain ⟨m,hm⟩ := finite_phases x S
    apply (finite_coverage hx hm).trans
    rw [← band_sum]
    exact hs.sum_le_tsum _ (fun j _ => share_nn hx j)
  rw [← le_antisymm (hs.tsum_le_of_sum_le hu) hl]
  exact hs.hasSum

theorem cycle_series (hx : x%2=1) (hc : Cyclic x) (i : ℤ) :
    ∑ k ∈ range (period x), share x (i+k) = component x := by
  obtain ⟨m,hm⟩ := hc.returns
  have hp : U^[m] x ∈ periodicPts U := mk_mem_periodicPts hm.1 hm.2
  rw [interval_sum,hm.floor_shift hx,add_sub_cancel_left,
    (meets_iter m x).component_eq,cycle_sum (odd_iter hx _) hp,← period_at hp]

end
end Collatz.Histories
