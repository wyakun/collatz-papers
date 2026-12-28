module

public import Weights.PathMeasure
public import Records.Drawdown

/-! First-prefix transfers without a measurability assumption on the target event. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 MeasureTheory
open scoped ENNReal

variable {i j m n : ℕ} {c C K : ℝ} {ν : Measure Ω} {z y : Ω}

def posAt (z : Ω) (i : ℕ) := level (takeBits i z) i
def valueAt (z : Ω) (i : ℕ) := flow 0 (takeBits i z) i
def segment (i : ℕ) (z : Ω) := cyl (takeBits i z)
def floorAt (R : ℝ) (z : Ω) (n : ℕ) := ∀ j ≤ n, -R ≤ posAt z j

lemma pos_on (z : Ω) (h : i ≤ n) : level (takeBits n z) i = posAt z i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [take_add,level_left _ _ le_rfl]
  rfl

lemma value_on (z : Ω) (h : i ≤ n) : flow 0 (takeBits n z) i = valueAt z i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [take_add,flow_left _ _ le_rfl]
  rfl

lemma pos_pin (hz : y ∈ segment n z) (hi : i ≤ n) : posAt y i = posAt z i := by
  rw [← pos_on y hi,← pos_on z hi,show takeBits n y = takeBits n z from hz]

lemma seg_sub (h : i ≤ n) : segment n z ⊆ segment i z := by
  intro y hy
  change takeBits i y = takeBits i z
  rw [← front_take h y,← front_take h z,show takeBits n y = takeBits n z from hy]

lemma pos_add (z : Ω) (i j : ℕ) : posAt z (i+j) = posAt z i + posAt (shift i z) j := by
  rw [posAt,take_add,level_right _ _ le_rfl]
  rfl

lemma pos_step (z : Ω) (i : ℕ) : posAt z (i+1) ≤ posAt z i + 1 := by
  rw [pos_add,add_le_add_iff_left,posAt,level_last]
  have he : (count (takeBits 1 (shift i z)):ℝ) ≤ 1 := by exact_mod_cast count_le _
  push_cast
  linarith [slope_bias.1]

lemma pos_abs (z : Ω) (i : ℕ) : |posAt z i| ≤ i := by
  rw [posAt,level_last,abs_le]
  have he := Nat.cast_le (α := ℝ) |>.mpr (count_le (takeBits i z))
  constructor <;> nlinarith [slope_bias.1,slope_bias.2]

lemma cost_bound (z : Ω) {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hr : ∀ j < i, -R ≤ posAt z j) (hd : posAt z i ≤ D) (hi : i ≤ n) :
    logCost (valueAt z i) ≤ 1 + log (1+n) + log 3 * (R+D) := by
  have hf : valueAt z i ≤ (i:ℝ)*exp (log 3*(R+D)) := by
    apply Tails.flow_max le_rfl
    intro j hj
    rw [pos_on _ hj.le,pos_on _ le_rfl]
    linarith [hr j hj]
  have h₀ : 0 ≤ valueAt z i := flow_nn le_rfl _ _
  have h₁ : 1 ≤ exp (log 3*(R+D)) := one_le_exp (mul_nonneg log3pos.le (by positivity))
  have hn := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (exp_pos (log 3*(R+D))).le
  rw [logCost,add_assoc,← log_exp (log 3*(R+D)),← log_mul (by positivity) (exp_pos _).ne']
  exact add_le_add_right (log_le_log (by positivity) (by linarith)) _

lemma PathLaw.temporal (H : PathLaw ν c C)
    (hK : 0 ≤ K) (A F : Set Ω) (n : ℕ)
    (he : ∀ z ∈ A, ∃ i ≤ n, segment i z ⊆ F ∧ logCost (valueAt z i) ≤ K) :
    ν.real A ≤ C*K * central.real F := by
  let hp : IsProbabilityMeasure ν := H.probability
  let P (i : ℕ) (w : Bits i) := cyl w ⊆ F ∧ logCost (flow 0 w i) ≤ K
  let S (i : ℕ) := univ.filter fun w : Bits i => P i w ∧ ∀ j < i, ¬P j (front j w)
  let D := (range (n+1)).sigma S
  let U (a : Σ i : ℕ, Bits i) := cyl a.2
  have ht : A ⊆ ⋃ a ∈ D, U a := by
    intro z hz
    obtain ⟨i,hi,he'⟩ := he z hz
    have h : ∃ j, P j (takeBits j z) := ⟨i,he'⟩
    let j := Nat.find h
    have hj : j ≤ i := Nat.find_min' h he'
    refine Set.mem_iUnion₂.mpr ⟨⟨j,takeBits j z⟩,mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_filter.mpr ⟨mem_univ _,Nat.find_spec h,?_⟩⟩,rfl⟩
    intro k hk
    rw [front_take hk.le]
    exact Nat.find_min h hk
  have hd : (D : Set (Σ i : ℕ, Bits i)).PairwiseDisjoint U := by
    rintro ⟨i,u⟩ hi ⟨j,v⟩ hj hij
    have ha := (mem_filter.mp (mem_sigma.mp hi).2).2
    have hb := (mem_filter.mp (mem_sigma.mp hj).2).2
    apply Set.disjoint_left.mpr
    intro z hu hv
    change takeBits i z = u at hu
    change takeBits j z = v at hv
    subst u v
    rcases lt_trichotomy i j with hl|rfl|hl
    · exact hb.2 i hl (by rw [front_take hl.le]; exact ha.1)
    · exact hij rfl
    exact ha.2 j hl (by rw [front_take hl.le]; exact hb.1)
  have hh : (⋃ a ∈ D, U a) ⊆ F := Set.iUnion₂_subset fun a ha =>
    (mem_filter.mp (mem_sigma.mp ha).2).2.1.1
  apply (measureReal_mono (μ := ν) ht (measure_ne_top _ _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (measureReal_mono (μ := central) hh (measure_ne_top _ _))
    (mul_nonneg H.constant.le hK))
  rw [measureReal_biUnion_finset hd (fun _ _ => cyl_meas _) (fun _ _ => measure_ne_top _ _),
    measureReal_biUnion_finset hd (fun _ _ => cyl_meas _) (fun _ _ => measure_ne_top _ _),mul_sum]
  apply sum_le_sum
  intro a ha
  unfold U central
  rw [cyl_mass]
  exact (H.bound _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mem_filter.mp (mem_sigma.mp ha).2).2.1.2 H.constant.le)
    (wt_pos slope_bias _).le)

end
end Collatz.Weights
