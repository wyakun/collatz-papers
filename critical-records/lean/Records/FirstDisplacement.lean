module

public import Records.ShortShift

/-! Lemma 7.1 at both signs of the duration difference. The refined bound
charges only the ones, and keeps the depth of the removed prefix. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Finset Function Real

noncomputable section

variable {S i s n m J k D X Z : ℕ} {w : Bits S} {B U t ε : ℝ}

/-- The discrete derivative of the running count is the input bit. -/
lemma input_total (w : Bits S) : ∑ j ∈ range S, input w j = (count w : ℝ) := by
  suffices h : ∀ i ≤ S, ∑ j ∈ range i, input w j = (ones w i : ℝ) from h S le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ,ih (by omega),input_step w hi]

/-- Only odd inputs contribute to the normalized intercept. -/
lemma barrier_cost_count (h : barriers m J B U w) :
    flow 0 w S ≤ gain w * (count w * exp B / 3) := by
  have hg := gain_pos w
  rw [flow_expansion w le_rfl,mul_zero,zero_add]
  calc
    _ ≤ ∑ j ∈ range S, input w j * (gain w * exp B / 3) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      rw [term_log]
      rcases input_binary w hj' with ho|ho
      · simp [ho]
      have hb := (h j hj'.le (.inr ho)).1
      rw [ho]
      linarith only [mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (show -walk w j ≤ B by linarith)) hg.le]
    _ = _ := by rw [← sum_mul,input_total]; ring

/-- A signed difference of durations gives a dyadic displacement. -/
lemma signed_depth_identity (hx : oddCount X s = k) (hz : oddCount Z D = k)
    (he : T^[s] X = T^[D] Z) :
    (num (bits X s) : ℝ) / 3^k - (2:ℝ)^((s:ℤ)-D) * (num (bits Z D) / 3^k) =
      (2:ℝ)^((s:ℤ)-D) * Z - X := by
  have h := bits_affine X s
  rw [he,bits_affine Z D,rate_eq,rate_eq,hx,hz,biasTerm,biasTerm,flow_num,flow_num] at h
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast]
  field_simp at h ⊢
  linarith only [h]

/-- The signed formula determines the old suffix, including its leading
zeros, once its length and count and the competing numerator are fixed. -/
lemma signed_depth_unique {v v' : Bits s} {r : ℤ} {c Δ : ℝ}
    (hv : count v = k) (hv' : count v' = k)
    (h : (num v : ℝ) / 3^k - (2:ℝ)^r * (c / 3^k) = Δ)
    (h' : (num v' : ℝ) / 3^k - (2:ℝ)^r * (c / 3^k) = Δ) : v = v' := by
  apply num_injective (hv.trans hv'.symm)
  have he := sub_left_inj.mp (h.trans h'.symm)
  exact_mod_cast (div_left_inj₀ (by positivity : (3:ℝ)^k ≠ 0)).mp he

/-- The absolute displacement in the paper's units with the original
threshold β = ε/(1+ℓ)^2. Here ℓ = n-k and i is the duration of that prefix. -/
theorem depth_offset_fine {v : Bits (i+s)} (hw : witness n m t ε v X Z k D)
    (hb : barriers m J B U v) (hc : count v = n)
    (hk : oddCount (T^[i] X) s = k) (hε : 0 < ε) :
    let β := ε / (1+((n-k:ℕ):ℝ))^2
    |(2:ℝ)^((s:ℤ)-D) * Z - (T^[i] X : ℝ)| ≤
      (2:ℝ)^((s:ℤ)-D) * (n * exp B / (3*β) + 1/3) := by
  intro β
  have hβ : 0 < β := by unfold β; positivity
  have hz := rate_pos Z D
  obtain ⟨_,hz',hgain⟩ := hw.bound hb
  have hratio : β * rate X (i+s) ≤ rate Z D := by
    unfold β
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact hgain
  have hx : biasTerm X (i+s) ≤ rate X (i+s) * (n * exp B / 3) := by
    rw [biasTerm,rate,hw.1.1,← hc]
    exact barrier_cost_count hb
  have hpeak : biasTerm X (i+s) ≤ rate Z D * (n * exp B / (3*β)) := by
    apply hx.trans
    rw [show (n:ℝ) * exp B / (3*β) = n * exp B / 3 / β by ring,
      ← mul_div_assoc (rate Z D),le_div_iff₀ hβ]
    linarith only [mul_le_mul_of_nonneg_right hratio
      (by positivity : 0 ≤ (n:ℝ) * exp B / 3)]
  let W := (n:ℝ) * exp B / (3*β) + 1/3
  have h₁ : biasTerm X (i+s) ≤ rate Z D * W := by
    unfold W; linarith only [hpeak,hz]
  have h₂ : biasTerm Z D ≤ rate Z D * W := by
    unfold W; linarith only [hpeak,hz']
  have hf := paired_window (j := 0) (X := X) (Z := Z) (i := i) (s := s) (d := D)
    (a := s) (e := D) (by simpa using hw.2.2.2.1)
    (by simpa using hk.trans hw.2.2.2.2.1.symm) (Nat.add_comm _ _) h₁
    (by simpa using h₂)
  rw [iterate_zero_apply,mul_left_comm ((2:ℝ)^s)] at hf
  have ht := (mul_le_mul_iff_right₀ hz).mp hf
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast]
  rw [show (2:ℝ)^s / 2^D * Z - (T^[i] X : ℝ) =
        (2^s * (Z:ℝ) - 2^D * (T^[i] X : ℝ)) / 2^D by field_simp,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2^D),div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^D)).mpr
  unfold initialDifference at ht
  push_cast at ht
  exact ht

/-- Lemma 7.1. Both signs of r are allowed. The last clause recovers the
whole input from the prescribed prefix, competing suffix and displacement. -/
theorem first_displacement {v : Bits (i+s)} (hw : witness n m t ε v X Z k D)
    (hb : barriers m J B U v) (hc : count v = n)
    (hcut : oddCount X i + k = n) (hε : 0 < ε) :
    let r : ℤ := (s:ℤ)-D
    let β := ε / (1+((n-k:ℕ):ℝ))^2
    let z : ℝ := (num (bits Z D) : ℝ)
    let Δ := (num (bits (T^[i] X) s) : ℝ)/3^k - (2:ℝ)^r * (z/3^k)
    rate Z D / gain v = (2:ℝ)^r * exp (-walk v i) ∧
    Δ = (2:ℝ)^r * Z - (T^[i] X : ℝ) ∧
    (num v : ℝ) = 3^k * (num (bits X i) : ℝ) + 2^i * (2^r * z + 3^k * Δ) ∧
    |Δ| ≤ (2:ℝ)^r * (n * exp B / (3*β) + 1/3) ∧
    ∀ u : Bits s, count u = k → (num u : ℝ)/3^k - (2:ℝ)^r * (z/3^k) = Δ →
      Fin.append (bits X i) u = v := by
  intro r β z Δ
  have hk : oddCount (T^[i] X) s = k := by
    simpa using same_k hw hc (Nat.le_add_right i s) hcut
  have hd : Δ = (2:ℝ)^r * Z - (T^[i] X : ℝ) :=
    signed_depth_identity hk hw.2.2.2.2.1 (by rw [← iterate_split,hw.2.2.2.1])
  have he : Fin.append (bits X i) (bits (T^[i] X) s) = v :=
    (append_bits X i s).symm.trans hw.1.1
  have hcount := (count_bits (T^[i] X) s).trans hk
  refine ⟨?_,hd,?_,?_,?_⟩
  · have hr := comparison_ratio (a := s) (e := D) hw hc hcut rfl
    have hp := rate_pos X i
    have hq := rate_pos X (i+s)
    rw [← hw.1.1,exp_neg,prefix_rate X (i+s) (Nat.le_add_right _ _),
      show gain (bits X (i+s)) = rate X (i+s) from rfl]
    unfold r
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast]
    field_simp
    linarith only [hr]
  · rw [← he,num_append,hcount,M,N]
    push_cast
    unfold Δ
    field_simp
    ring
  · rw [hd]
    exact depth_offset_fine hw hb hc hk hε
  · intro u hu h
    rw [signed_depth_unique hu hcount h (show
      (num (bits (T^[i] X) s) : ℝ)/3^k - (2:ℝ)^r * (z/3^k) = Δ from rfl)]
    exact he

/-- Finite bounds for Corollary 7.3 at the actual odd cut. Taking the
logarithmic scales gives a two-sided logarithmic bound for s-D. -/
theorem early_cut {v : Bits (i+s)} {L : ℕ}
    (hw : witness n m t ε v X Z k D) (hb : barriers m J B U v)
    (hc : count v = n) (hcut : oddCount X i + k = n) (ho : T^[i] X % 2 = 1)
    (hε : 0 < ε) (hs : s < D+L) (hu : (2:ℝ)^L * (1+n)^2 < ε * exp U) :
    let ℓ := oddCount X i
    ℓ < J ∧ i * log 2 ≤ ℓ * log 3 + B ∧
    walk v i + log ε - 2 * log (1+(ℓ:ℝ)) ≤ ((s:ℝ)-D) * log 2 ∧
    ((s:ℝ)-D) * log 2 < L * log 2 := by
  intro ℓ
  have hi : i ≤ i+s := Nat.le_add_right _ _
  have he : ones v i = ℓ := by rw [← hw.1.1,ones_bits X hi]
  have hbar := hb i hi (by
    rcases hi.eq_or_lt with h|h
    · exact .inl h
    exact .inr (by rw [← hw.1.1]; simp [input,h,bits,ho]))
  have ht : n-k = ℓ := by unfold ℓ; omega
  have hg := (hw.bound hb).2.2
  rw [show rate X (i+s) = gain v by rw [rate,hw.1.1],ht] at hg
  have hr : ε/(1+(ℓ:ℝ))^2 ≤ rate Z D / gain v :=
    (div_le_div_iff₀ (by positivity) (gain_pos v)).mpr hg
  rw [(first_displacement hw hb hc hcut hε).1] at hr
  have hlow := log_le_log (by positivity) hr
  rw [log_div hε.ne' (by positivity),log_pow,log_mul (by positivity) (exp_pos _).ne',
    log_zpow,log_exp] at hlow
  push_cast at hlow
  have hupper : ((s:ℝ)-D) * log 2 < L * log 2 := by
    apply mul_lt_mul_of_pos_right _ (log_pos (by norm_num : (1:ℝ)<2))
    exact sub_lt_iff_lt_add'.mpr (by exact_mod_cast hs)
  refine ⟨?_,?_,by linarith only [hlow],hupper⟩
  · by_contra! hj
    have hm := hw.2.1
    have hv := hbar.2 (by rwa [he]) (by rw [hc,he]; omega)
    have hcap := log_lt_log (by positivity) hu
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
      log_mul hε.ne' (exp_pos _).ne',log_exp] at hcap
    push_cast at hcap
    have hmono := log_le_log (by positivity : (0:ℝ) < 1+ℓ)
      (show (1:ℝ)+ℓ ≤ 1+n by gcongr; omega)
    linarith only [hlow,hupper,hv,hcap,hmono]
  · have h := hbar.1
    rw [walk,he] at h
    linarith only [h]

end
end Collatz.B2
