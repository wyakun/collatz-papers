module

public import Collatz.Rates.Measure
public import Collatz.Rates.Geometric

/-!
# Summation over free lengths

At fixed excess, all layers use the same number of zeros. Their distinct
suffix lengths allow a single application of the waiting estimate.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {d t : ℕ} {q : ℝ}

lemma free_inj (hd : 0 < d) (ht : bar t + zeros d ≤ t) :
    Set.InjOn (fun k => free d k t) (range (stop d t) : Set ℕ) := by
  intro i hi j hj he
  have h1 := (fitted hd ht (mem_range.mp hi)).1
  have h2 := (fitted hd ht (mem_range.mp hj)).1
  change free d i t = free d j t at he
  exact Nat.eq_of_mul_eq_mul_left hd (by omega)

theorem layers_hit (hq : Tilt q) (hd : 0 < d) (ht : bar t + zeros d ≤ t)
    (P : Bits t → Prop) (h : ℕ) :
    ∑ k ∈ range (stop d t), mass q d k t h P ≤ 1/(1-q) := by
  let s := t - zeros d - (bar t+h)
  calc
    _ ≤ ∑ k ∈ range (stop d t), hit q s (free d k t) :=
      sum_le_sum fun k hk => mass_hit hq (fitted hd ht (mem_range.mp hk)).1 h
    _ = ∑ L ∈ (range (stop d t)).image (fun k => free d k t), hit q s L :=
      (sum_image (f := hit q s) (free_inj hd ht)).symm
    _ ≤ ∑ L ∈ range (t+1), hit q s L := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro L hL
        obtain ⟨k,_,rfl⟩ := mem_image.mp hL
        rw [mem_range,free]
        omega
      exact fun i _ _ => hit_nonneg hq.bias _ _
    _ ≤ _ := waiting_upper hq.bias _ _

noncomputable def hiUpper (d : ℕ) (q : ℝ) :=
  cost d q * (1/(1-q)) * geom (Z q) + 1

lemma hiUpper_pos (hq : Tilt q) (d : ℕ) : 0 < hiUpper d q := by
  have h1 := cost_pos hq d
  have h2 := hq.bias.compl.1
  have h3 := geom_pos hq.odds
  unfold hiUpper
  positivity

lemma flat_sum (hq : Tilt q) (hd : 0 < d) (hr : rho d q = 1) (ht : bar t + zeros d ≤ t) :
    ∑ k ∈ range (stop d t), part d k t High ≤
      scale q t * cost d q * (1/(1-q)) * geom (Z q) := by
  have hs := scale_pos hq t
  have hc := cost_pos hq d
  have hz := hq.odds.1
  have hq1 := hq.bias.compl.1
  have he (k : ℕ) (hk : k ∈ range (stop d t)) :
      part d k t High = ∑ h ∈ range (t+1), scale q t * cost d q * Z q^h * mass q d k t h High := by
    rw [measure_change hq (fitted hd ht (mem_range.mp hk)).1 (fun _ h => h)]
    simp only [hr,one_pow,mul_one]
  rw [sum_congr rfl he,sum_comm]
  calc
    _ ≤ ∑ h ∈ range (t+1), scale q t * cost d q * (1/(1-q)) * Z q^h := by
      apply sum_le_sum
      intro h _
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (layers_hit hq hd ht High h) (by positivity)).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_plain hq.odds _) (by positivity)

theorem higher_endpoint_upper (hd : 3 ≤ d) (ht : bar t + zeros d ≤ t) :
    endpoint d t ≤ scale (qd d) t * hiUpper d (qd d) := by
  have h0 : 0 < d := by omega
  have hq := tilt_qd hd
  have ht0 := zeros_pos d
  have hb : bar t ≤ t := by omega
  have hh := omitted_scale hq h0 hb
  rw [flat_higher hd,one_pow,mul_one] at hh
  rw [endpoint_as (by omega : 2 ≤ d) (by omega)]
  refine (truncated h0 (stop_le h0 hb) High).2.trans ?_
  exact (add_le_add (flat_sum hq h0 (flat_higher hd) ht) hh).trans_eq
    (by unfold hiUpper; ring)

end Collatz.Rates
