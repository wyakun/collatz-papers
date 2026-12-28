module

public import Weights.Count

/-! A whole band supplies large entry scores. Passing from powers of three to a continuous cutoff. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates Histories
open B2 (theta)
open Bridge (decay decay_pos)
variable {x n N k S : ℕ} {Y D u : ℝ}

lemma entropy_add (n k : ℕ) :
    B2.Band.entropyScale (n+k) = B2.Band.entropyScale n*B2.Band.entropyScale k := by
  simp only [B2.Band.entropyScale,Nat.cast_add,mul_add,rpow_add (by norm_num : (0:ℝ)<3)]

lemma E_power (n : ℕ) :
    B2.Band.entropyScale n = ((3:ℝ)^n)^theta := by
  rw [B2.Band.entropyScale,← rpow_natCast_mul (by norm_num : (0:ℝ)≤3),mul_comm]

lemma band_labels (hu : 0 < u) (hs : S ∈ B2.Band.slots D n)
    (hk : exp (D*log 2)/(u/2) ≤ 3^k) (hx : x ∈ selected n u) (hd : dur n x = S) :
    x ∈ heavy (3^(n+k)) := by
  have hl := (abs_le.mp (B2.duration_log (B2.Band.in_slots.mp hs))).1
  have hp : (2:ℝ)^S ≤ 3^n * exp (D*log 2) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_exp]
    linarith
  rw [heavy_iff (by positivity)]
  have hm := new_lower hx hu
  rw [hd] at hm
  apply le_trans _ (hm.trans ((mass_eq (mem_selected.mp hx).1).symm.le.trans (mass_peak _ _)))
  rw [← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),pow_add]
  rw [div_le_iff₀ (by positivity : 0 < u/2)] at hk
  linarith only [hp,mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ 3^n)]

theorem count_lower :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ N : ℕ in atTop,
      l*B2.Band.size N ≤ ((heavy (3^N)).card:ℝ) := by
  obtain ⟨D,u,b,_,hu,hb,h⟩ := band_exists
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (exp (D*log 2)/(u/2)) (by norm_num : (1:ℝ)<3)
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  have he := B2.Band.entropy_pos k
  refine ⟨b/B2.Band.entropyScale k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (M+k+1)] with N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ N by omega)
  rw [Nat.add_comm k n]
  obtain ⟨S,hs,hl⟩ := hM n (by omega)
  have ht : (selected n u).filter (fun x => dur n x = S) ⊆ heavy (3^(n+k)) :=
    fun _ hx => band_labels hu hs hk.le (mem_filter.mp hx).1 (mem_filter.mp hx).2
  rw [← slice_count (by omega) hu.le] at hl
  apply le_trans _ (hl.trans (Nat.cast_le.mpr (card_le_card ht)))
  rw [B2.Band.size,B2.Band.size,entropy_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (B2.decay_antitone (Nat.le_add_right n k)) (B2.Band.entropy_pos n).le) hb.le)
  exact le_of_eq (by field_simp)

def indexAt (Y : ℝ) := ⌊log Y/log 3⌋₊
def countScale (Y : ℝ) := Y^theta / (√(log Y))^3

lemma indexAt_tends : Tendsto indexAt atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_log_atTop.atTop_div_const log3pos)

structure Cut (N : ℕ) (Y : ℝ) : Prop where
  hn : 1 ≤ N
  lo : 3^N ≤ Y
  hi : Y ≤ 3^(N+1)
  left : rt N ≤ 2*√(log Y)
  right : √(log Y) ≤ 2*rt N

lemma cuts : ∀ᶠ Y : ℝ in atTop, Cut (indexAt Y) Y := by
  filter_upwards [indexAt_tends.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with Y hn hy
  have hy' : 0 < Y := by linarith
  let N := indexAt Y
  have hl : (N:ℝ)*log 3 ≤ log Y :=
    (le_div_iff₀ log3pos).mp (Nat.floor_le (div_nonneg (log_pos hy).le log3pos.le))
  have hu : log Y < (N+1:ℝ)*log 3 :=
    (div_lt_iff₀ log3pos).mp (Nat.lt_floor_add_one _)
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have ht := rt_pos N
  have hlog := sqrt_pos.mpr (log_pos hy)
  have hs := sq_sqrt (log_pos hy).le
  change Cut N Y
  refine ⟨hn,?_,?_,?_,?_⟩
  · rw [← log_le_log_iff (by positivity) hy',log_pow]
    exact hl
  · rw [← log_le_log_iff hy' (by positivity),log_pow,Nat.cast_add_one]
    exact hu.le
  · have he : 1 ≤ log 3 := by linarith only [log_three_gt_d9]
    nlinarith [rt_sq N,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ))]
  have he : log 3 ≤ 2 := by linarith only [log_three_lt_d9]
  nlinarith [rt_sq N,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N+1:ℝ))]

end
end Collatz.Weights
