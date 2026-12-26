module

public import Records.Windows

/-! Sum over the signed displacements at a fixed duration split.
The factor 2^r combines with the Bernoulli weight before any sum
over the time difference. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical
open GapLaw (radius)

noncomputable section

def decay := 2*(1-slope)

lemma decay_bounds : 0 < decay ∧ decay < 1 := by
  unfold decay
  constructor <;> linarith [slope_bounds.1,slope_bias.2]

variable {a b d e D l r : ℕ} {cs ts : List Cut} {δ K B v : ℝ}

def offsets (r U : ℕ) : Finset ℤ := Icc (-(2^r*U:ℤ)) (2^r*U)

lemma offsets_card (r U : ℕ) : ((offsets r U).card:ℝ) ≤ 2^r*(2*(U:ℝ)+1) := by
  have ht : (offsets r U).card = 2*(2^r*U)+1 := by
    rw [offsets,Int.card_Icc]
    have he : (2:ℤ)^r*U+1 - -(2^r*U) = (↑(2*(2^r*U)+1:ℕ):ℤ) := by push_cast; ring
    rw [he,Int.toNat_natCast]
  rw [ht]
  push_cast
  linarith only [one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 2)]

theorem shortening_price
    (hf : ∀ j ≥ D, FreeAt B v j)
    (h₁ : Fits B v D 0 0 a cs)
    (h₂ : Fits B v D (a+b+r+e) (a+b+r+e) d ts)
    (ho : ∀ i ∈ cs, i.b ≤ a+b+r+e ∨ d = 0) (hl : l ≤ a+b) (k U : ℕ) :
    E slope (fun p : Bits (a+b) => prob slope (fun x : Bits (e+d+r) =>
      ∃ Δ ∈ offsets r U, shortened (d := e+d) (ts ++ cs) l k r Δ p x)) ≤
        (2*(U:ℝ)+1) * decay^r * cost (ts ++ cs) := by
  apply le_trans (b := E slope (fun p : Bits (a+b) => ∑ Δ ∈ offsets r U,
      prob slope (shortened (d := e+d) (ts ++ cs) l k r Δ p)))
  · apply E_mono slope_bias
    intro p
    simpa only [false_or,prob_false,zero_add] using
      or_union_bound (offsets r U) (fun _ : Bits (e+d+r) => False)
        (fun Δ => shortened (d := e+d) (ts ++ cs) l k r Δ p)
  rw [E_sum]
  apply le_trans (b := ∑ _Δ ∈ offsets r U, (1-slope)^r * cost (ts ++ cs))
  · exact sum_le_sum fun i _ => same_depth hf h₁ h₂ ho hl k i
  rw [sum_const,nsmul_eq_mul]
  have hn : 0 ≤ cost (ts ++ cs) := by rw [cost_append]; exact mul_nonneg h₂.cost_nonneg h₁.cost_nonneg
  apply le_trans (mul_le_mul_of_nonneg_right (offsets_card r U)
    (mul_nonneg (pow_nonneg slope_bias.compl.1.le _) hn))
  rw [decay,mul_pow]
  exact le_of_eq (by ring)

theorem shortening_linear (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {a b r e d : ℕ} {cs ts : List Cut},
      Spaced δ K n 0 a cs → Spaced δ K n (a+b+r+e) d ts →
      (∀ i ∈ cs, i.b ≤ a+b+r+e ∨ d = 0) → 1/radius c n ≤ volume (ts ++ cs) →
      ∀ {l : ℕ}, l ≤ a+b → ∀ k U : ℕ,
      E slope (fun p : Bits (a+b) => prob slope (fun x : Bits (e+d+r) =>
        ∃ Δ ∈ offsets r U, shortened (d := e+d) (ts ++ cs) l k r Δ p x)) ≤
          (2*(U:ℝ)+1) * decay^r * (3^(ts ++ cs).length * volume (ts ++ cs)) := by
  obtain ⟨v,hv,h⟩ := free_at_large lines logs (show 0 < 2*K/δ by positivity)
  obtain ⟨D,hD⟩ := eventually_atTop.mp h
  refine ⟨min v (1/3600)*δ,by positivity,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (((max D 3600:ℕ):ℝ)/δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro a b r e d cs ts h₁ h₂ ho hw l hl k U
  have ht : ((max D 3600:ℕ):ℝ) ≤ δ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hN.le.trans (by exact_mod_cast hn))
  rw [show volume (ts ++ cs) = volume ts * volume cs by simp [volume]] at hw
  exact shortening_price hD
    (h₁.fit hv hδ hK ht (hw.trans (mul_le_of_le_one_left h₁.vol.1.le h₂.vol.2)))
    (h₂.fit hv hδ hK ht (hw.trans (mul_le_of_le_one_right h₂.vol.1.le h₁.vol.2)))
    ho hl k U

end
end Collatz.B2
