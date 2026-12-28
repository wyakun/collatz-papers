module

public import Weights.SlowDimension
public import Weights.Passage

/-! Equality at time 29, sharpness of the one-bit starting time,
and the extremal level stated directly in terms of 2-adic points. -/

@[expose] public section

namespace Collatz.Weights
namespace Slow

open Histories B2 Function Finset Clock
open scoped Classical

noncomputable section

variable {x y s n t k m a b q d r i : ℕ}

open Rates Squares.Distances
lemma boundary_fails {X S : ℕ} (hw : Win depth X) (hs : dur depth X = i) (hl : i ≤ S) :
    ¬ pass (route (X%modulus) (bits X S) i) (flow 0 (bits X S) i) := by
  intro h
  have hp := h.2.2
  rw [route_bits _ hl,flow_bits _ hl,
    table_period (show T^[i] X % modulus ≡ T^[i] X [MOD 3^depth] from Nat.mod_mod _ _)] at hp
  have hr := (retained_iff.mpr hw).2.1
  change Starts.time depth X = i at hs
  have hv := (Starts.time_data hw.1 depth).1
  rw [hs] at hv
  rw [Starts.intercept,hs,biasTerm,flow_bits X le_rfl,← hv] at hr
  exact hp.ne hr.symm

theorem last_failure :
    ∃ x S i : ℕ, Starts.retained 14 0 x ∧ Starts.time 14 x = S ∧ i = 29 ∧ i ≤ S ∧
      ¬ pass (route (x%modulus) (bits x S) i) (flow 0 (bits x S) i) := by
  obtain ⟨x,hx,he,hd⟩ := long_label 3 (by decide : 1 ≤ 3)
  have hw : Win 14 x := (mem_labels.mp hx).1
  have hu : dur 14 x = 31 := hd
  have hp : dur 13 x = 29 := by
    change itinerary (13+1) x = longWord 3 1 at he
    rw [Squares.Distances.itinerary_append] at he
    have hi : Squares.Distances.itinerary 13 x = extreme 3 :=
      List.append_inj_left (t₂ := [2]) he (by rw [Squares.Distances.itinerary_length]; decide)
    rw [dur,hi]
    decide
  exact ⟨x,31,29,retained_iff.mpr hw,hu,rfl,by decide,boundary_fails
    (Win.prefix (n := 13) (k := 1) hw (by decide)) hp (by decide)⟩

open Filter Real MeasureTheory
open scoped ENNReal Topology

theorem all_prefix {n x : ℕ} (hw : Win n x) :
    ∀ j, 0 < j → j ≤ n → 4*dur j x < 9*j :=
  fun _ hj hn => Clock.sharp_duration (Clock.earlier hw hj hn)

theorem example_word : itinerary 13 961634209 = Clock.extreme 3 :=
  Clock.unique_extreme (x := 961634209) (k := 3) Clock.example_win Clock.example_orbit.2

theorem every_competitor {q r x y k : ℕ} (hr : r ≤ 3) (hx : x%2=1)
    (hy : y%2=1) (he : itinerary (4*q+1+r) y = longWord q r)
    (hk : k ≤ 4*q+1+r) (hxy : U^[k] x = U^[4*q+1+r] y) :
    ∃ b : ℕ, 431 * bias k x + 3^k / (2:ℝ)^dur k x * b ≤ topValue r ∧
      (119 ≤ b ∨ b=15 ∧ (dur k x + waitFor r)%9=2) := by
  have h := (ready_word hy hr he).align.mono hk
  rw [← hxy] at h
  obtain ⟨b,hb,hp⟩ := project_ready hx hr h
  exact ⟨b,hp,hb⟩

theorem exact_actual {n x : ℕ} (hn : 5≤n)
    (he : bits x (stamp (parity Slow.point) n+1) =
      takeBits (stamp (parity Slow.point) n+1) (parity Slow.point)) :
    Win n x ∧ Histories.margin n x=5/27 := by
  have hn' : 0<n := by omega
  have hc : (0:ℝ) ≤ 5/27 := by norm_num
  have hhit (c:ℝ) := hit_iff (c:=c) hn' he (Nat.lt_succ_self _)
  obtain ⟨hr,hd⟩ := (hhit (5/27)).mp (stamp_hit point_survives hc hn')
  have h0 := Starts.retained_mono hr hc
  have hm := (Energy.threshold h0).mpr hr
  rw [margin_eq] at hm
  refine ⟨retained_iff.mp h0,le_antisymm ((advantage_exact hn).mp ?_) hm⟩
  refine ⟨_,(hhit _).mpr ⟨(Energy.threshold h0).mp ?_,hd⟩⟩
  exact (margin_eq _ _).symm.le

theorem slowest_nonempty : Slow.point ∈ Clock.slowest :=
  Clock.min_subset (by norm_num : (0:ℝ)≤5/27) Slow.minimal_level

theorem maximal_as_points :
    address '' {z | z ∈ remains 0 ∧ ∃ᶠ q : ℕ in atTop, stamp z (4*q+1) = 9*q+2}
      = {Slow.point} := by
  ext y
  constructor
  · rintro ⟨z,⟨hz,h⟩,rfl⟩
    rw [(maximal_repeated hz).mp h,address_parity]
    rfl
  · rintro (rfl : y = Slow.point)
    have h0 := remains_zero point_survives (by norm_num)
    exact ⟨parity Slow.point,⟨h0,(maximal_repeated h0).mpr rfl⟩,address_parity _⟩

theorem near_minimum_explicit {s : ℝ} (hs : 0<s) :
    ∃ δ : ℝ, 0<δ ∧ minimalRate+δ < 0 ∧
      Measure.hausdorffMeasure s (address '' {z | z∈remains 0 ∧
        ∃ᶠ n:ℕ in atTop, X z n ≤ (minimalRate+δ)*n})=0 := by
  obtain ⟨d,hd,hv,h⟩ := Clock.near_minimum hs
  exact ⟨d,hd,hv,by simpa only [largeLoss,neg_mul,neg_neg] using h⟩

end
end Slow
end Collatz.Weights
