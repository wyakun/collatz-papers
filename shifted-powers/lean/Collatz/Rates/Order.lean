module

public import Collatz.Rates.Tilt
public import Collatz.Rates.Atoms

/-!
# Positive two-sided order estimates

All eventual comparisons are on the natural numbers. The threshold
and both constants may depend on the fixed parameter.
-/

@[expose] public section

namespace Collatz.Rates

open Filter

open Real

/-- Two-sided comparison with a positive reference sequence, eventually. -/
def SameOrder (f g : ℕ → ℝ) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
    ∀ᶠ t in atTop, 0 < g t ∧ l * g t ≤ f t ∧ f t ≤ u * g t

variable {f g F G : ℕ → ℝ} {q l u : ℝ} {p : ℕ}

lemma SameOrder.congr (hf : SameOrder f F) (he : ∀ᶠ t in atTop, F t = G t) :
    SameOrder f G := by
  obtain ⟨l,u,hl,hu,h⟩ := hf
  refine ⟨l,u,hl,hu,?_⟩
  filter_upwards [h,he] with t hh ht
  rwa [← ht]

lemma SameOrder.div (hf : SameOrder f F) (hg : SameOrder g G) :
    SameOrder (fun t => f t / g t) (fun t => F t / G t) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,h'⟩ := hg
  refine ⟨a/d,b/c,div_pos ha hd,div_pos hb hc,?_⟩
  filter_upwards [h,h'] with t h1 h2
  obtain ⟨hF,hf1,hf2⟩ := h1
  obtain ⟨hG,hg1,hg2⟩ := h2
  have hgt := (mul_pos hc hG).trans_le hg1
  have hft := (mul_pos ha hF).trans_le hf1
  refine ⟨div_pos hF hG,?_,?_⟩
  · rw [div_mul_div_comm]
    exact div_le_div₀ hft.le hf1 hgt hg2
  rw [div_mul_div_comm]
  exact div_le_div₀ (mul_pos hb hF).le hf2 (mul_pos hc hG) hg1

lemma rt_compare {t : ℕ} (ht : 0 < t) :
    √(t:ℝ) ≤ rt t ∧ rt t ≤ 2*√(t:ℝ) := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h1 := sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
  have h2 := rt_sq t
  have h3 : 0 < √(t:ℝ) := by positivity
  constructor <;> nlinarith [rt_pos t]

theorem order_scaled (hq : Tilt q) (hl : 0 < l) (hu : 0 < u)
    (h : ∀ᶠ t in atTop, scale q t * l ≤ f t * rt t^p ∧ f t * rt t^p ≤ scale q t * u) :
    SameOrder f (fun t => exp (-(t:ℝ)*J q) / (√(t:ℝ))^p) := by
  have hz := hq.odds.1
  refine ⟨Z q*l/2^p,u,by positivity,hu,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t hh ht
  have hs := scale_pos hq t
  have h0 := rt_pos t
  have hp : 0 < √(t:ℝ) := by positivity
  have hx := (mul_pos hs hl).trans_le hh.1
  have hf : 0 < f t := pos_of_mul_pos_left hx (pow_pos h0 _).le
  obtain ⟨h1,h2⟩ := rt_compare ht
  obtain ⟨h3,h4⟩ := scale_bounds hq t
  refine ⟨by positivity,?_,?_⟩
  · rw [div_mul_div_comm,← mul_pow,div_le_iff₀ (by positivity)]
    calc
      _ = (Z q * exp (-(t:ℝ)*J q))*l := by ring
      _ ≤ scale q t*l := mul_le_mul_of_nonneg_right h3 hl.le
      _ ≤ _ := hh.1
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h2 p) hf.le
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ f t * rt t^p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h1 p) hf.le
    _ ≤ _ := hh.2
    _ ≤ _ := by rw [mul_comm u]; exact mul_le_mul_of_nonneg_right h4 hu.le

end Collatz.Rates
