module

public import Collatz.Rates.Tilt

/-!
# Cutting off the valuation layers

Truncation at the threshold retains only long free suffixes. All omitted
layers, including the all-odd word, have a single geometric bound.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {d k t K : ℕ}

noncomputable def part (d k t : ℕ) (P : Bits t → Prop) :=
  (1/2^(k+1)) * conditionalShell d k t P

noncomputable def stop (d t : ℕ) := cutoff d (bar t)

lemma stop_iff (hd : 0 < d) : k < stop d t ↔ d*k < bar t := by
  rw [stop,← not_le,cutoff_iff hd,not_le]

lemma stop_le (hd : 0 < d) (ht : bar t ≤ t) : stop d t ≤ cutoff d t :=
  (cutoff_iff hd).mpr (ht.trans ((cutoff_iff hd).mp le_rfl))

lemma part_nonneg (d k t : ℕ) (P : Bits t → Prop) : 0 ≤ part d k t P := by
  unfold part conditionalShell
  positivity

lemma part_le (d k t : ℕ) (P : Bits t → Prop) : part d k t P ≤ 1/2^(k+1) := by
  have hc : shellCount d k t P ≤ 2 ^ free d k t := by
    rw [← bits_card,← card_univ]
    apply card_filter_le
  apply mul_le_of_le_one_right (by positivity)
  rw [conditionalShell,div_le_one (by positivity)]
  exact_mod_cast hc

private lemma omitted (d t K r : ℕ) (P : Bits t → Prop) :
    (∑ i ∈ range r, part d (K+i) t P) + 1/2^(K+r) ≤ 1/2^K := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,add_assoc,← Nat.add_assoc]
    apply le_trans _ ih
    apply add_le_add_right
    have he : (1:ℝ)/2^(K+r+1) + 1/2^(K+r+1) = 1/2^(K+r) := by
      rw [pow_succ]
      field_simp
      ring
    exact (add_le_add_left (part_le d (K+r) t P) _).trans_eq he

theorem truncated (hd : 0 < d) (hK : K ≤ cutoff d t) (P : Bits t → Prop) :
    (∑ k ∈ range K, part d k t P) ≤ probability d t P ∧
    probability d t P ≤ (∑ k ∈ range K, part d k t P) + 1/2^K := by
  rw [probability_law hd]
  generalize cutoff d t = m at *
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hK
  change (∑ k ∈ range K, part d k t P) ≤
    (∑ k ∈ range (K+r), part d k t P) + (if P (allOdd t) then 1/2^(K+r) else 0) ∧
    (∑ k ∈ range (K+r), part d k t P) + (if P (allOdd t) then 1/2^(K+r) else 0) ≤ _
  rw [sum_range_add,add_assoc]
  constructor
  · exact le_add_of_nonneg_right (add_nonneg (sum_nonneg fun i _ => part_nonneg _ _ _ _)
      (by split <;> positivity))
  exact add_le_add_right ((add_le_add_right (show
    (if P (allOdd t) then (1:ℝ)/2^(K+r) else 0) ≤ 1/2^(K+r) by split <;> first | rfl | positivity)
    _).trans (omitted d t K r P)) _

lemma survival_as (hd : 2 ≤ d) (ht : 0 < t) :
    survival d t = probability d t Safe := by
  simp only [survival,probability,survival_event hd ht]

lemma endpoint_as (hd : 2 ≤ d) (ht : 0 < t) :
    endpoint d t = probability d t High := by
  simp only [endpoint,probability,endpoint_event hd ht]

lemma fitted (hd : 0 < d) (ht : bar t + zeros d ≤ t) (hk : k < stop d t) :
    d*k + zeros d + free d k t = t ∧ 0 < free d k t := by
  have h := (stop_iff hd).mp hk
  unfold free
  omega

lemma part_lower (hd : 0 < d) (ht : bar t + zeros d ≤ t) (hk : k < stop d t)
    (P : Bits t → Prop) : part d k t P ≤ probability d t P :=
  (single_le_sum (s := range (stop d t)) (f := fun i => part d i t P)
    (fun i _ => part_nonneg _ _ _ _) (mem_range.mpr hk)).trans
    (truncated hd (stop_le hd (by omega : bar t ≤ t)) P).1

lemma tilt_cancel {q : ℝ} (hq : Tilt q) : B q * Z q * (2*q) = 1 := by
  have h1 := hq.bias.1
  have h2 := hq.bias.compl.1
  unfold B Z
  field_simp

lemma rho_pow (d k : ℕ) (q : ℝ) : rho d q ^ k = (2*q)^(d*k) / 2^k := by
  rw [rho,div_pow,pow_mul]

theorem omitted_scale {q : ℝ} (hq : Tilt q) (hd : 0 < d) (ht : bar t ≤ t) :
    1/2^stop d t ≤ scale q t * rho d q ^ stop d t := by
  have hk : bar t ≤ d*stop d t := (cutoff_iff hd).mp le_rfl
  rw [rho_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb := hq.bpos
  have hz := hq.odds.1
  calc
    (1:ℝ) = (B q * Z q * (2*q))^bar t := by rw [tilt_cancel hq,one_pow]
    _ = B q^bar t * Z q^bar t * (2*q)^bar t := by rw [mul_pow,mul_pow]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.base.le ht)
      (pow_pos hz _).le) (pow_le_pow_right₀ hq.twice.le hk)
      (pow_pos (zero_lt_one.trans hq.twice) _).le (scale_pos hq t).le

end Collatz.Rates
