module

public import Records.ComparisonCost

/-! Section 7. A residual witness has small initial data and starts early. The inequalities are finite and can be applied before any asymptotic choice of constants. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {n m p S k D X Z j J l L E b Q H R u : ℕ}
    {w : Bits S} {t B U ε a : ℝ}

structure ShortBudget (S n m J l L E b Q H R u : ℕ) (B U ε a : ℝ) : Prop where
  positive : 0 < L
  eps : 0 < ε
  protect : l ≤ m
  leave : u+L+Q*b ≤ l
  box : L+E ≤ H
  lower : (3:ℝ)^J * exp B ≤ 2^u
  upper : (2:ℝ)^L * (1+n)^2 < ε * exp U
  reverse : (2:ℝ)^L * exp B * (1+n)^2 ≤ 2^E * ε
  span : (2:ℝ)^L * spanCost n S B ε ≤ R
  diagonal : exp (4*a*l*log 3) * (peakBudget S B + 2^L*exp B/3) < 2^b

lemma tail_count (X j S : ℕ) (hj : j ≤ S) :
    oddCount X j + oddCount (T^[j] X) (S-j) = oddCount X S := by
  rw [← oddCount_add,Nat.add_sub_of_le hj]

lemma same_k (hw : witness n m t ε w X Z k D) (hc : count w=n)
    (hj : j ≤ S) (hk : oddCount X j + k=n) : oddCount (T^[j] X) (S-j)=k := by
  have ht := tail_count X j S hj
  rw [← count_bits X S,hw.1.1,hc] at ht
  omega

lemma prefix_rate (X S : ℕ) (hj : j ≤ S) :
    exp (walk (bits X S) j) = rate X j := by
  rw [rate_eq,walk,ones_bits X hj,exp_sub,exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3),
    exp_log (by norm_num : (0:ℝ)<2)]

lemma comparison_ratio {a e : ℕ} (hw : witness n m t ε w X Z k D) (hc : count w=n)
    (hk : oddCount X j + k=n) (ht : j+a+D=S+e) :
    rate X S * 2^a = rate Z D * 2^e * rate X j := by
  have hn : oddCount X S=n := by rw [← count_bits,hw.1.1,hc]
  rw [rate_eq,rate_eq,rate_eq,hn,hw.2.2.2.2.1,← hk,pow_add]
  have hh : (2:ℝ)^j*2^a*2^D=2^S*2^e := by rw [← pow_add,← pow_add,← pow_add,ht]
  field_simp
  linarith only [hh]

lemma cut_barrier (hb : barriers m J B U w) (hx : bits X S = w) (hj : j < S)
    (ho : T^[j] X%2=1) :
    1 ≤ rate X j * exp B ∧
    (J ≤ oddCount X j → oddCount X j ≤ count w-m → exp U ≤ rate X j) := by
  subst w
  have h := hb j hj.le (Or.inr (by simp [input,hj,bits,ho]))
  rw [ones_bits X hj.le] at h
  rw [← prefix_rate X S hj.le,← exp_add]
  exact ⟨one_le_exp_iff.mpr (by linarith [h.1]),fun hj hk => exp_le_exp.mpr (h.2 hj hk)⟩

lemma short_data (h : ShortBudget S n m J l L E b Q H R u B U ε a)
    (hs : screen n p m J t B U ε w) (hw : witness n m t ε w X Z k D)
    (hj : j < S) (hk : oddCount X j+k=n) (ho : T^[j] X%2=1)
    (hL : S < j+D+L) :
    let A := leftTime S j D
    let e := rightTime S j D
    j+A+Q*b ≤ l ∧ A+e ≤ H ∧
    |initialDifference (T^[j] X) Z A e| ≤ (R:ℤ) ∧ rate Z D ≤ rate X S * (2^L*exp B) := by
  intro A e
  have ht : j+A+D=S+e := aligned_times S j D
  have ha : A ≤ L := by
    have := h.positive
    unfold A leftTime
    omega
  obtain ⟨_,_,hb,hc,_⟩ := hs
  obtain ⟨h₁,h₂⟩ := cut_barrier hb hw.1.1 hj ho
  have eq := comparison_ratio hw hc hk ht
  have hq := (hw.bound hb).2.2
  have hz := rate_pos Z D
  have hx := rate_pos X S
  have hp := rate_pos X j
  have he := h.eps
  have hs' : (2:ℝ)^A ≤ 2^L := pow_le_pow_right₀ (by norm_num) ha
  have hm : (1+((n-k:ℕ):ℝ))^2 ≤ (1+(n:ℝ))^2 := by gcongr; omega
  have h₀ : 1 ≤ (2:ℝ)^e := one_le_pow₀ (by norm_num)
  have hg : rate Z D ≤ rate X S * (2^L*exp B) := by
    calc
      _ ≤ rate Z D * 2^e * (rate X j * exp B) := by
        exact (le_mul_of_one_le_right hz.le h₀).trans (le_mul_of_one_le_right (by positivity) h₁)
      _ = rate X S * 2^A * exp B := by rw [← mul_assoc,eq]
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have htv : (2:ℝ)^e * rate X j * ε ≤ 2^L * (1+n)^2 := by
    apply (mul_le_mul_iff_right₀ hz).mp
    calc
      _ = ε * rate X S * 2^A := by linear_combination -ε * eq
      _ ≤ _ := by
        apply (mul_le_mul hq hs' (by positivity) (by positivity)).trans
        linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ rate Z D * 2^L)]
  have her : e ≤ E := by
    have hex : (2:ℝ)^e*ε ≤ 2^E*ε := by
      apply le_trans _ h.reverse
      linarith only [mul_le_mul_of_nonneg_right htv (exp_pos B).le,
        mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^e * ε)]
    exact (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le.mp
      ((mul_le_mul_iff_left₀ he).mp hex)
  have ho' : oddCount X j < J := by
    by_contra! h'
    have hk' := hw.2.1
    have hh := h₂ h' (by omega)
    linarith only [htv,h.upper,mul_le_mul_of_nonneg_right
      (hh.trans (le_mul_of_one_le_left hp.le h₀)) he.le]
  have hju : j ≤ u := by
    apply (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le.mp
    apply le_trans _ h.lower
    rw [rate_eq,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) ho'.le) (exp_pos B).le)
  refine ⟨by have := h.leave; omega,by have := h.box; omega,?_,hg⟩
  have hh : |(initialDifference (T^[j] X) Z A e:ℝ)| ≤ 2^A * spanCost n S B ε := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hj.le
    have hc' := same_k hw hc (Nat.le_add_right j s) hk
    rw [Nat.add_sub_cancel_left] at hc'
    exact depth_offset hw hb hc' (by omega) he
  have hi := peak_nn S B
  have hsp : 0 ≤ spanCost n S B ε := by unfold spanCost; positivity
  exact_mod_cast hh.trans ((mul_le_mul_of_nonneg_right hs' hsp).trans h.span)

end
end Collatz.B2
