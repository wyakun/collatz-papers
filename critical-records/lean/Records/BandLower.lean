module

public import Records.BandPick

/-! Critical-band lower bound at every sufficiently large depth. No diophantine hypothesis enters the argument. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {S n L t r R : ℕ} {K y : ℝ} {x : Bits S}

lemma gain_large (h : pinned 0 y x) (hy : (L:ℝ)+2 ≤ y) :
    (3/2:ℝ)^L ≤ gain x/6 := by
  rw [← gain_log,walk_eq,← show level x S = height slope 1 x S from rfl,h.2]
  apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num : (3:ℝ)/2 ≤ 3) L)
  apply le_trans _ (div_le_div_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hy log3.le)) (by norm_num))
  rw [add_mul,exp_add,exp_nat_mul,two_mul,exp_add,exp_log (by norm_num : (0:ℝ)<3)]
  linarith [show (0:ℝ)<3^L by positivity]

lemma clean_total (hn : 0 < n) (h : Budgets K L)
    (he : y = ((n+L:ℕ):ℝ)-S*slope) (hy : (L:ℝ)+2 ≤ y) (hu : y ≤ L+3)
    (hS : 32*(L+3:ℝ) ≤ varBit slope * rt S) :
    db S / 64 ≤ ∑ r ∈ range (S+extra L+1), costs K n S L r := by
  have hh : 1 ≤ y := by linarith
  have hC : |((n+L:ℕ):ℝ)-((S:ℝ)+1)*slope| ≤ L+3 := by
    rw [abs_le]
    constructor <;> linarith [slope_bias.1,slope_bias.2]
  apply le_trans (b := y*db S/64)
  · gcongr
    exact le_mul_of_one_le_left (decay_pos S).le hh
  apply (clean_mass h he hh hC hS).trans
  apply le_trans _ (unions (range (S+extra L+1))
    (fun r => represented n L r K (margin L r)))
  apply prob_mono slope_bias
  intro x hx
  exact clean_code hx hn h.hl he (gain_large hx.1 hy)

lemma large_rt (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ varBit slope * rt n := by
  have hv := varBit_pos slope_bias
  obtain ⟨N,hN⟩ := exists_nat_gt ((C/varBit slope)^2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : (N:ℝ) ≤ n := by exact_mod_cast hn
  rw [mul_comm,← div_le_iff₀ hv]
  nlinarith [rt_pos n,rt_sq n]

lemma db_compare (hs : S ≤ 2*n) : db n ≤ 8*db S := by
  have he : rt S ≤ 2 * rt n := by
    have hu : (S:ℝ) ≤ 2*n := by exact_mod_cast hs
    nlinarith [rt_pos n,rt_pos S,rt_sq n,rt_sq S]
  rw [Collatz.Bridge.decay,Collatz.Bridge.decay,← div_eq_mul_one_div,
    div_le_div_iff₀ (pow_pos (rt_pos _) _) (pow_pos (rt_pos _) _)]
  simpa [mul_pow,show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ (rt_pos S).le he 3

lemma choose_time (hn : 9 ≤ n) :
    ∃ S : ℕ, n ≤ S ∧ S ≤ 2*n ∧ 2 ≤ (n:ℝ)-S*slope ∧ (n:ℝ)-S*slope ≤ 3 := by
  let S := ⌊((n:ℝ)-2)/slope⌋₊
  have h : (9:ℝ) ≤ n := by exact_mod_cast hn
  have hp := slope_bias.1
  have h₁ : (S:ℝ)*slope ≤ n-2 :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (by linarith) hp.le))
  have h₂ : (n:ℝ)-2 < (S+1)*slope :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have h₃ := mul_le_mul_of_nonneg_left slope_bounds.2.le (Nat.cast_nonneg (α := ℝ) S)
  have h₄ := mul_le_mul_of_nonneg_left slope_bounds.1.le (Nat.cast_nonneg (α := ℝ) S)
  exact ⟨S,by exact_mod_cast (show (n:ℝ) ≤ S by linarith [slope_bias.2]),
    by exact_mod_cast (show (S:ℝ) ≤ 2*n by linarith),
    by linarith,by linarith [slope_bias.2]⟩

lemma in_band (hr : r ≤ R) (ht : t+r = S+extra L)
    (hl : 2 ≤ (n:ℝ)-S*slope) (hu : (n:ℝ)-S*slope ≤ 3) :
    |(t:ℝ)-log 3/log 2*n| ≤ 6+R+extra L := by
  have hp := slope_bias.1
  have he : log 3/log 2 = 1/Rates.slope := by rw [Rates.slope,one_div,inv_div]
  have h : (S:ℝ) ≤ (n:ℝ)/Rates.slope := (le_div_iff₀ hp).mpr (by linarith)
  have h' : (n:ℝ)/Rates.slope ≤ S+6 := (div_le_iff₀ hp).mpr (by linarith [slope_bounds.1])
  have ht' : (t:ℝ)+r=S+extra L := by exact_mod_cast ht
  have hr' : (r:ℝ) ≤ R := by exact_mod_cast hr
  rw [he,one_div,inv_mul_eq_div,abs_le]
  constructor <;> linarith

theorem critical_lower :
    ∃ D u c : ℝ, 0 < D ∧ 0 < u ∧ u ≤ 1/3 ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, |(t:ℝ)-log 3/log 2*n| ≤ D ∧
        ∀ v : ℝ, v ≤ u → c*db n ≤ prob slope (actual n v (S := t)) := by
  obtain ⟨K,L,h⟩ := budgets_exist
  obtain ⟨R,hR⟩ := tail_exists L K 3
  have hf := fraction_pos K L
  have hm := margin_pos h.hl R
  refine ⟨6+R+extra L,min (margin L R) (1/3),fraction K L/8,by positivity,
    by positivity,min_le_right _ _,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 9,large_rt (32*(L+3:ℝ))] with n hn hh
  obtain ⟨S,hs,hs',hl,hu⟩ := choose_time hn
  have hn' : 0 < n := by omega
  have he := clean_total hn' h (S := S) rfl (by push_cast; linarith)
    (by push_cast; linarith) (hh.trans (mul_le_mul_of_nonneg_left (rt_mono hs)
      (varBit_pos slope_bias).le))
  obtain ⟨r,hr,hj,hp⟩ := pick hn' h.hl hR hu he
  refine ⟨_,in_band hr (Nat.sub_add_cancel hj) hl hu,?_⟩
  intro v hv
  apply le_trans _ (hp.trans (prob_mono slope_bias fun _ hx =>
    shrink_actual hx (le_trans hv (min_le_left _ _))))
  linarith only [mul_le_mul_of_nonneg_left (db_compare hs') hf.le]

end Band

end
end Collatz.B2
