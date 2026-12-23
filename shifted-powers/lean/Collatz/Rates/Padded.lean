module

public import Collatz.Rates.Suffix
public import Collatz.Rates.Window

/-!
# First-descent mass at a fixed endpoint

Round each length up by one to d symbols. At most d lengths are charged
to each available valuation layer. The reversed barrier costs a constant.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {q c : ℝ} {d t N n k : ℕ}

lemma reverse_height (hw : Window d q t N c) (hL : n ≤ N+d) (w : Bits n)
    (hs : zc w = need d t) : (n:ℝ)*c ≤ height slope (-1) w n := by
  have hh := hw.density hL
  rw [← hs,zc_cast] at hh
  rw [height]
  unfold count at hh
  linarith only [hh]

lemma reverse_seed (hq : Tilt q) (hd : 0 < d) (hw : Window d q t N c)
    (hk : k < stop d t) (hL : free d k t ≤ N+d) :
    c * hit q (need d t) (free d k t) ≤ mass q d k t 0 Safe := by
  obtain ⟨hf,hl⟩ := fitted hd hw.fit hk
  let L := free d k t
  have hr := rotation_bound hq.bias slope_bias
    (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
    (fun w : Bits L => zc w = need d t)
    (fun u v h => by simp only [zc,h]) (reverse_height hw hL)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hl)
  rw [← mul_assoc]
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold mass
  rw [← prob_rev q (Slice d k t 0 Safe)]
  apply prob_mono hq.bias
  intro w h
  apply slice_reverse hf
  · have he := h.1
    have hc := count_le w
    have hfit := hw.fit
    unfold zc need at he
    rw [count_rev]
    unfold L at *
    omega
  rw [rev_rev]
  exact h.2

private noncomputable def box (q : ℝ) (d t n k : ℕ) :=
  if n < free d k t ∧ free d k t ≤ n+d then mass q d k t 0 Safe else 0

private lemma box_nonneg (hq : Tilt q) (d t n k : ℕ) : 0 ≤ box q d t n k := by
  unfold box
  split
  · exact mass_nonneg hq _ _ _ _ _
  exact le_refl _

private lemma row (hq : Tilt q) (hd : 0 < d) (hw : Window d q t N c) (hn : n < N) :
    c * q^d * hit q (need d t) n ≤ ∑ k ∈ range (stop d t), box q d t n k := by
  by_cases hs : need d t ≤ n
  · obtain ⟨k,hk,h1,h2⟩ := hw.padding hd hn hs
    refine le_trans ?_ (single_le_sum (f := box q d t n) (fun i _ => box_nonneg hq _ _ _ _)
      (mem_range.mpr hk))
    rw [box,ite_eq_left (And.intro h1 h2),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hit_pad hq.bias _ h1.le h2) hw.pos.le).trans
      (reverse_seed hq hd hw hk (by omega))
  rw [hit_zero q (by omega : n < need d t),mul_zero]
  exact sum_nonneg fun i _ => box_nonneg hq _ _ _ _

private lemma columnSum (hq : Tilt q) (d t k N : ℕ) :
    ∑ n ∈ range N, box q d t n k ≤ d * mass q d k t 0 Safe := by
  let L := free d k t
  let I := (range N).filter (fun n => n < L ∧ L ≤ n+d)
  have hI : I ⊆ Ico (L-d) L := by
    intro n hn
    have hh := (mem_filter.mp hn).2
    exact mem_Ico.mpr (by omega)
  have hd : I.card ≤ d := by
    have h := card_le_card hI
    rw [Nat.card_Ico] at h
    omega
  unfold box
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (mass_nonneg hq _ _ _ _ _)

theorem layers_lower (hq : Tilt q) (hd : 0 < d) (hw : Window d q t N c) :
    c * q^d * c / d ≤ ∑ k ∈ range (stop d t), mass q d k t 0 Safe := by
  rw [div_le_iff₀' (by positivity : (0:ℝ) < d)]
  calc
    _ ≤ c * q^d * ∑ n ∈ range N, hit q (need d t) n :=
      mul_le_mul_of_nonneg_left (waiting_lower hq.bias hw.pos.le hw.len hw.mean)
        (mul_nonneg hw.pos.le (pow_pos hq.bias.1 _).le)
    _ ≤ ∑ n ∈ range N, ∑ k ∈ range (stop d t), box q d t n k := by
      rw [mul_sum]
      exact sum_le_sum fun n hn => row hq hd hw (mem_range.mp hn)
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun k _ => columnSum hq d t k N

noncomputable def hiLower (d : ℕ) (q : ℝ) :=
  cost d q * (margin q * q^d * margin q / d)

lemma hiLower_pos (hd : 3 ≤ d) : 0 < hiLower d (qd d) := by
  have hq := tilt_qd hd
  have hc := cost_pos hq d
  have hp := hq.bias.1
  have hm := margin_pos (qd_lt_slope hd)
  have hd' : 0 < d := by omega
  unfold hiLower
  positivity

theorem higher_survival_lower (hd : 3 ≤ d)
    (hw : Window d (qd d) t N (margin (qd d))) :
    scale (qd d) t * hiLower d (qd d) ≤ survival d t := by
  have h0 : 0 < d := by omega
  have hq := tilt_qd hd
  have hr := zeros_pos d
  have hf := hw.fit
  have ht : 0 < t := by omega
  have hs := scale_pos hq t
  have hc := cost_pos hq d
  rw [survival_as (by omega : 2 ≤ d) ht,hiLower,← mul_assoc]
  have hK := stop_le h0 (by omega : bar t ≤ t)
  refine le_trans ?_ (truncated h0 hK Safe).1
  refine (mul_le_mul_of_nonneg_left (layers_lower hq h0 hw) (mul_pos hs hc).le).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have he := term_lower hq (fitted h0 hf (mem_range.mp hk)).1
    (P := Safe) (fun _ hu => hu.high ht) (Nat.zero_le t)
  simpa only [flat_higher hd,one_pow,pow_zero,mul_one] using he

end Collatz.Rates
