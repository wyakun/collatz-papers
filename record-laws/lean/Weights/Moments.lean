module

public import Weights.Tails

/-! The critical moment with the full bit-time minimum. Natural logarithms are used for both gains and depths. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Histories
open Bridge (decay decay_pos)
variable {n S x : ℕ} {c b t e C k : ℝ}

/-- Gain and greatest loss of log gain, on the natural scale. -/
def logGain (n x : ℕ) := log 3 * distance n (dur n x)
def draw (n x : ℕ) := log 3 * dip (bits x (dur n x))
def moment (e t : ℝ) (n : ℕ) :=
  ∑ x ∈ labels n, price theta ^ dur n x * exp (e*draw n x + t*max (logGain n x) 0)

lemma logGain_eq (n x : ℕ) : logGain n x = n*log 3-dur n x*log 2 := by
  unfold logGain distance
  rw [mul_sub,mul_comm (log 3) (n:ℝ),mul_left_comm, mul_comm (log 3),slope_log]

lemma label_level (hn : 0 < n) (hx : x ∈ labels n) :
    level (bits x (dur n x)) (dur n x) = distance n (dur n x) := by
  have hb : x ∈ Energy.allStarts n (dur n x) 0 := by
    rw [← duration_slice hn le_rfl,selected_zero]
    exact mem_filter.mpr ⟨hx,rfl⟩
  exact at_level (in_wordsAt.mpr (Energy.actual_bits hn hb).1)

lemma draw_both (hn : 0 < n) (hx : x ∈ labels n) :
    0 ≤ draw n x ∧ -logGain n x ≤ draw n x := by
  refine ⟨mul_nonneg log3pos.le (dip_pos _),?_⟩
  rw [logGain,← label_level hn hx,← mul_neg]
  exact mul_le_mul_of_nonneg_left (dip_end _) log3pos.le

lemma moment_joint (hn : 0 < n) (e t : ℝ) :
    moment e t n =
      ∑ S ∈ times n 0, ∑ w ∈ wordsAt n S 0, joint (t*log 3) (e*log 3) S w := by
  rw [← sum_words hn le_rfl (joint _ _),selected_zero,moment]
  apply sum_congr rfl
  intro x hx
  unfold joint logGain draw
  rw [label_level hn hx,← mul_zero (log 3),← mul_max_of_nonneg _ _ log3pos.le]
  rw [add_comm,← mul_assoc,← mul_assoc e,mul_zero]

lemma row_sum (he : 0 < e) (hk : 0 < k) (hC : 0 < C) (h : TailBound e t k C)
    (hn : 30 ≤ n) :
    ∑ S ∈ times n 0, ∑ w ∈ wordsAt n S 0, joint t (e/2) S w ≤
      (C * exp (e/2) * geom (e/2) * (2*geom (k*Rates.slope))) * decay n := by
  let K := C * decay n * exp (e/2) * geom (e/2)
  have hd := decay_pos n
  have hg := geom_pos (by positivity : 0 < e/2)
  have hp : 0 ≤ K := by unfold K; positivity
  have hu : ∀ S ∈ times n 0, ∑ w ∈ wordsAt n S 0, joint t (e/2) S w ≤
      K*exp (-k*|distance n S|) := by
    intro S hS
    exact (joint_row he hC h hn (in_times hS) 0).trans_eq (by unfold K; ring)
  apply (sum_le_sum hu).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (lattice_geom (Nat.cast_nonneg n) slope_bias.1 hk _) hp).trans_eq (by unfold K; ring)

/-- One depth exponent works simultaneously for all positive-part moments below the threshold. -/
theorem critical_moment (cert : Grid.Certificate) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t < p → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 30 ≤ n → moment ε t n ≤ C * decay n := by
  obtain ⟨e,he,H⟩ := slices cert
  refine ⟨e/2/log 3,div_pos (by positivity) log3pos,?_⟩
  intro t ht ht'
  obtain ⟨k,C,hk,hC,h⟩ := H (t*log 3) (mul_nonneg ht log3pos.le) ((lt_div_iff₀ log3pos).mp ht')
  refine ⟨C * exp (e/2) * geom (e/2) * (2*geom (k*Rates.slope)),?_,?_⟩
  · have := geom_pos (by positivity : 0 < e/2)
    have h₁ := geom_pos (mul_pos hk slope_bias.1)
    positivity
  intro n hn
  rw [moment_joint (by omega),div_mul_cancel₀ _ log3pos.ne']
  exact row_sum he hk hC h hn

end
end Collatz.Weights
