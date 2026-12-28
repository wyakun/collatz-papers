module

public import Weights.Density
public import Weights.Null

/-! Odd times on an infinite path and conversion of bit-time envelopes to the log gain. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 Histories MeasureTheory

def stamp (z : Ω) (n : ℕ) := sInf {S | z ∈ hit n 0 S}
def X (z : Ω) (n : ℕ) := (n:ℝ) * log 3 - stamp z n * log 2

def rising (z : Ω) := ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
  ∀ᶠ n in atTop, 0 < X z n ∧ X z n = (n:ℝ)^((1:ℝ)/2+e n)

def risingSet (c : ℝ) := address '' {z | z ∈ remains c ∧ rising z}

variable {z : Ω} {c C : ℝ} {n S : ℕ} {ν : Measure Ω}

lemma stamp_hit (hz : z ∈ remains c) (hc : 0 ≤ c) (hn : 0 < n) :
    z ∈ hit n c (stamp z n) := by
  have hr : z ∈ run n c := by
    obtain _|i := n
    · omega
    exact Set.mem_iInter.mp hz i
  have h : z ∈ run n 0 := run_mono hn le_rfl hc hr
  have hh : z ∈ hit n 0 (stamp z n) := Nat.sInf_mem (show {S | z ∈ hit n 0 S}.Nonempty from h)
  obtain ⟨S,hS⟩ := hr
  rwa [hit_unique hn hh hS]

lemma stamp_range (hz : z ∈ remains c) (hc : 0 ≤ c) (hn : 0 < n) :
    n ≤ stamp z n ∧ stamp z n < 3*n := by
  obtain ⟨x,hx,he,_⟩ := hit_label hn hc (stamp_hit hz hc hn)
  rw [← he]
  exact selected_dur hn hx

lemma stamp_top (hz : z ∈ remains c) (hc : 0 ≤ c) : Tendsto (stamp z) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop i] with n hn hi
  exact hi.trans (stamp_range hz hc hn).1

lemma X_posAt (hz : z ∈ remains c) (hc : 0 ≤ c) (hn : 0 < n) :
    X z n = log 3 * posAt z (stamp z n) := by
  have he := (stamp_hit hz hc hn).1.1
  rw [X,posAt,level_last,he]
  linear_combination (stamp z n:ℝ)*slope_log

def ladder (z : Ω) (n : ℕ) := (blockOf (stamp z n):ℝ)+1

lemma ladder_top (hz : z ∈ remains c) (hc : 0 ≤ c) : Tendsto (ladder z) atTop atTop :=
  tendsto_atTop_add_const_right _ 1
    (tendsto_natCast_atTop_atTop.comp (block_top.comp (stamp_top hz hc)))

lemma stamp_log (hz : z ∈ remains c) (hc : 0 ≤ c) (hn : 0 < n) :
    ladder z n * (2*log 2) - (2*log 2+log 3) ≤ log n ∧
    log n ≤ ladder z n * (2*log 2) := by
  obtain ⟨h₁,h₂⟩ := stamp_range hz hc hn
  have hp := hn.trans_le h₁
  let k := blockOf (stamp z n)
  have hh := (inside hp).1.trans h₂.le
  have he := h₁.trans (inside hp).2
  have hx (j : ℕ) : log (spanAt j) = (j:ℝ)*(2*log 2) := by
    rw [span_sq,log_pow,unitAt,log_pow]; push_cast; ring
  have hr := log_le_log (Nat.cast_pos.mpr (span_pos _)) (Nat.cast_le.mpr hh)
  have hl := log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr he)
  rw [hx,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at hr
  rw [hx,Nat.cast_succ] at hl
  exact ⟨by unfold ladder; linarith,hl⟩

lemma X_log {k : ℕ} (hs : blockOf (stamp z n)=k) (he : X z n = log 3 * posAt z (stamp z n))
    (hl : lowerAt k < posAt z (stamp z n)) (hu : posAt z (stamp z n) < capAt k) :
    0 < X z n ∧
    ladder z n * log 2 + (log (log 3)-log 2)-2*log (ladder z n) ≤ log (X z n) ∧
    log (X z n) ≤ ladder z n * log 2 + (log (log 3)+log 8-log 2)+log (ladder z n) := by
  have hp := (lowerAt_pos k).trans hl
  have h₃ := log3pos
  have h₂ := unit_pos k
  rw [he,log_mul h₃.ne' hp.ne',ladder,hs]
  have hj := log_le_log (lowerAt_pos k) hl.le
  rw [lowerAt,log_mul h₂.ne' (tol_pos _).ne',tol,log_div (by norm_num) (by positivity),
    log_one,log_pow,unitAt,log_pow] at hj
  have hx := log_le_log hp (hu.le.trans (mul_le_mul_of_nonneg_left
    (rootLog_le k) (by positivity : (0:ℝ) ≤ 8*unitAt k)))
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) h₂.ne',unitAt,log_pow] at hx
  push_cast at hj
  exact ⟨mul_pos h₃ hp,by linarith only [hj],by linarith only [hx]⟩

end
end Collatz.Weights
