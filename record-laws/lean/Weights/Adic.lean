module

public import Weights.Cylinders
public import Mathlib.NumberTheory.Padics.ProperSpace

/-! The inverse parity map into the actual ring of 2-adic integers. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates IsUltrametricDist

abbrev Two := PadicInt 2
def rad (n : ℕ) : ℝ := ((2:ℝ)⁻¹)^n
lemma rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity
lemma rad_anti : Antitone rad := fun _ _ h =>
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma rad_limit : Tendsto rad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma bits_dist (x y n : ℕ) :
    dist (x:Two) (y:Two) ≤ rad n ↔ bits x n = bits y n := by
  rw [dist_comm,dist_eq_norm,bits_iff,Nat.modEq_iff_dvd]
  simpa only [Int.cast_sub,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,rad,
    zpow_neg,zpow_natCast,inv_pow] using
    (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := (y:ℤ)-x) (n := n))

lemma appr_dist (x : Two) (n : ℕ) : dist x (x.appr n : Two) ≤ rad n := by
  rw [dist_eq_norm]
  simpa only [rad,zpow_neg,zpow_natCast,Nat.cast_ofNat,inv_pow] using
    ((x - x.appr n).norm_le_pow_iff_mem_span_pow n).mpr (x.appr_spec n)

def approxLabel (z : Ω) (n : ℕ) : ℕ :=
  ((parity_bijective n).surjective (takeBits n z)).choose

lemma approach (z : Ω) {i n : ℕ} (hi : i ≤ n) :
    bits (approxLabel z n) i = takeBits i z :=
  read_short ((parity_bijective n).surjective (takeBits n z)).choose_spec hi

lemma ultra {x y z : Two} {a : ℝ} (hx : dist x y ≤ a) (hy : dist y z ≤ a) :
    dist x z ≤ a := (IsUltrametricDist.dist_triangle_max x y z).trans (max_le hx hy)

lemma locate (z : Ω) : ∃ x : Two, ∀ n, dist x (approxLabel z n : Two) ≤ rad n := by
  obtain ⟨x,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun n => (approxLabel z n : Two))
  refine ⟨x,fun n => le_of_tendsto (ht.dist tendsto_const_nhds) ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
  exact (bits_dist _ _ n).mpr ((approach z hk).trans (approach z le_rfl).symm)

def address (z : Ω) : Two := (locate z).choose

lemma address_label (z : Ω) (n : ℕ) : dist (address z) (approxLabel z n : Two) ≤ rad n :=
  (locate z).choose_spec n

lemma address_nat (z : Ω) (x n : ℕ) :
    dist (address z) (x:Two) ≤ rad n ↔ takeBits n z = bits x n := by
  rw [← approach z (le_refl n),← bits_dist]
  have he := address_label z n
  exact ⟨fun h => ultra (by rwa [dist_comm]) h,ultra he⟩

theorem address_dist (z y : Ω) (n : ℕ) :
    dist (address z) (address y) ≤ rad n ↔ takeBits n z = takeBits n y := by
  rw [← approach y (le_refl n),← address_nat]
  have he := address_label y n
  exact ⟨fun h => ultra h he,fun h => ultra h (by rwa [dist_comm])⟩

theorem address_injective : Injective address := by
  intro z y he
  ext i
  have ht := (address_dist z y (i+1)).mp (by rw [he,dist_self]; exact (rad_pos _).le)
  exact congrFun ht ⟨i,Nat.lt_succ_self _⟩

def parity (x : Two) : Ω := fun n => bits (x.appr (n+1)) (n+1) ⟨n,Nat.lt_succ_self _⟩

lemma take_parity (x : Two) (n : ℕ) :
    takeBits n (parity x) = bits (x.appr n) n := by
  ext i
  have hl := Nat.succ_le_of_lt i.isLt
  have he := (bits_dist (x.appr (i.val+1)) (x.appr n) (i.val+1)).mp (ultra
    (by rw [dist_comm]; exact appr_dist x _) ((appr_dist x n).trans (rad_anti hl)))
  exact congrFun he ⟨i,Nat.lt_succ_self _⟩

theorem address_parity (x : Two) : address (parity x) = x := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply ge_of_tendsto rad_limit
  exact Eventually.of_forall fun n => ultra
    ((address_nat _ _ _).mpr (take_parity x n)) (by rw [dist_comm]; exact appr_dist x n)

theorem parity_address (z : Ω) : parity (address z) = z :=
  address_injective (address_parity _)

set_option maxHeartbeats 500000 in
lemma address_continuous : Continuous address := by
  refine continuous_iff_continuousAt.mpr fun z => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := (rad_limit.eventually (gt_mem_nhds hε)).exists
  filter_upwards [(cyl_clopen (takeBits n z)).2.mem_nhds (show z ∈ cyl (takeBits n z) from rfl)]
    with y hy
  exact ((address_dist y z n).mpr hy).trans_lt hn

def paths (c : ℝ) : Set Two := address '' remains c
def tree : Set Two := paths 0

lemma paths_sub {c : ℝ} (hc : 0 ≤ c) : paths c ⊆ tree :=
  Set.image_mono fun _ hz => Set.mem_iInter.mpr fun n =>
    run_mono (Nat.succ_pos n) le_rfl hc (Set.mem_iInter.mp hz n)

end
end Collatz.Weights
