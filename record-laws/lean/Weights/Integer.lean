module

public import Weights.Subroot

/-! The embedded ordinary integers and the actual accelerated map. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 Histories
variable {z : Ω} {x n S : ℕ} {c : ℝ}

lemma address_hit (ha : address z = x) (hn : 0 < n) :
    z ∈ hit n c S ↔ Starts.retained n c x ∧ dur n x = S := by
  have he := (address_nat z x (S+1)).mp (by rw [ha,dist_self]; exact (rad_pos _).le)
  exact hit_iff hn he.symm (Nat.lt_succ_self _)

theorem integer_tree (x : ℕ) : (x:Two) ∈ tree ↔ Permanent x := by
  constructor
  · rintro ⟨z,hz,he⟩ n hn
    exact retained_iff.mp ((address_hit he hn).mp (stamp_hit hz le_rfl hn)).1
  intro hx
  refine ⟨parity x,Set.mem_iInter.mpr (fun i => ?_),address_parity x⟩
  exact ⟨dur (i+1) x,(address_hit (address_parity x) (Nat.succ_pos _)).mpr
    ⟨retained_iff.mpr (hx _ (Nat.succ_pos _)),rfl⟩⟩

lemma orbit_gain (hx : Win n x) :
    exp ((n:ℝ)*log 3-dur n x*log 2) ≤ (U^[n] x:ℝ) := by
  rw [orbit_affine,exp_sub,exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3),
    exp_log (by norm_num : (0:ℝ)<2)]
  have hp : (1:ℝ) ≤ x := by exact_mod_cast Histories.nat_pos hx.1
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (Histories.gain_pos n x).le hp)
    (hx.2.1.symm ▸ table_nn _ _)

theorem rising_integer (hc : 0 ≤ c) (hx : (x:Two) ∈ risingSet c) :
    Permanent x ∧ Tendsto (fun n => U^[n] x) atTop atTop := by
  have hp := (integer_tree x).mp (rising_sub hc hx)
  obtain ⟨z,⟨hz,hr⟩,he⟩ := hx
  refine ⟨hp,(tendsto_natCast_atTop_iff (R := ℝ)).mp ?_⟩
  apply tendsto_atTop_mono' _ _ (Real.tendsto_exp_atTop.comp hr.tends)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hd := ((address_hit he hn).mp (stamp_hit hz hc hn)).2
  rw [comp_apply,X,← hd]
  exact orbit_gain (hp n hn)

end
end Collatz.Weights
