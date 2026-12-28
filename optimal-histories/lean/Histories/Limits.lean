module

public import Histories.Variation
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Convergence in total mass and in the sum of absolute errors. No assumption on the orbit components is needed. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

def atom (x : ℕ) := ⨅ n : ℕ, score (n+1) x
def total := ∑' x, atom x
def excess := total - log (4/3)

theorem score_limit (x : ℕ) : Tendsto (fun n => score n x) atTop (𝓝 (atom x)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  apply tendsto_atTop_ciInf
  · intro n m h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    dsimp only
    rw [show n+k+1=n+1+k by omega]
    exact score_anti (by omega) k x
  · refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact score_nn _ _

lemma atom_le (x : ℕ) (hn : 0 < n) : atom x ≤ score n x := by
  apply le_of_tendsto (score_limit x)
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact score_anti hn j x

theorem mass_limit (x : ℕ) : Tendsto (fun n => mass n x) atTop (𝓝 (atom x)) :=
  (score_limit x).congr' (EventuallyEq.symm (eventually_mass x))

lemma atom_nn (x : ℕ) : 0 ≤ atom x :=
  ge_of_tendsto (mass_limit x) (Eventually.of_forall (fun n => mass_nn n x))

lemma atom_envelope (x : ℕ) : atom x ≤ envelope x :=
  le_of_tendsto (mass_limit x) (Eventually.of_forall (fun n => mass_envelope n x))

theorem atom_summable : Summable atom :=
  Summable.of_nonneg_of_le atom_nn atom_envelope envelope_summable

lemma atom_one : atom 1 = log (4/3) :=
  tendsto_nhds_unique_of_eventuallyEq (mass_limit 1) tendsto_const_nhds
    (by filter_upwards [eventually_gt_atTop 0] with n hn using mass_one hn)

lemma permanent_of_atom (h : 0 < atom x) : Permanent x :=
  fun _ hn => score_pos.mp (h.trans_le (atom_le x hn))

lemma atom_zero (h : ¬Permanent x) : atom x = 0 :=
  le_antisymm (not_lt.mp (mt permanent_of_atom h)) (atom_nn x)

lemma vanishes (h : ¬Permanent x) : ∀ᶠ n in atTop, mass n x = 0 := by
  filter_upwards [eventually_dead h] with n hn
  exact mass_out fun hx => hn (mem_labels.mp hx).1

theorem board_limit : Tendsto board atTop (𝓝 total) := by
  simp only [funext board_tsum,total]
  apply tendsto_tsum_of_dominated_convergence envelope_summable mass_limit
  exact Eventually.of_forall fun n x => by
    rw [Real.norm_of_nonneg (mass_nn n x)]; exact mass_envelope n x

theorem mass_l1 : Tendsto (fun n => ∑' x, |mass n x - atom x|) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun n x => |mass n x - atom x|) (g := fun _ => 0)
    (envelope_summable.add envelope_summable) (fun x => by
      simpa using ((mass_limit x).sub (tendsto_const_nhds (x := atom x))).abs)
    (Eventually.of_forall fun n x => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (mass_nn n x),abs_of_nonneg (atom_nn x)]
      exact add_le_add (mass_envelope n x) (atom_envelope x))
  simpa using h

theorem size_decay (n : ℕ) : size (n+1) ≤ ratio^n * size 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (size_step (Nat.succ_pos n)).trans (mul_le_mul_of_nonneg_left ih ratio_pos.le)

theorem size_limit : Tendsto size atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ => size_nn _) size_decay
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt).mul_const (size 1)

theorem upper_limit : Tendsto upper atTop (𝓝 excess) := by
  unfold upper
  simpa [excess] using
    (board_limit.sub_const (log (4/3))).add (size_limit.const_mul 28)

theorem excess_nonneg : 0 ≤ excess := by
  rw [excess, sub_nonneg, ← atom_one]
  exact atom_summable.le_tsum 1 (fun _ _ => atom_nn _)

theorem excess_lt_upper (hn : 0 < n) : excess < upper n := by
  refine lt_of_le_of_lt (le_of_tendsto upper_limit ?_) (upper_decreases hn)
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (upper_decreases (by omega : 0 < m)).le.trans ih

end
end Collatz.Histories
