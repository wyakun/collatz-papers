module

public import Records.PrefixOrders
public import Records.Period

/-! A uniform threshold for the comparison in the introduction. This elementary bound is used only at fixed depth. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {X Y Z W k n : ℕ} {g m f b : ℝ}

/-- Move a history to any positive odd endpoint in its ternary class. -/
theorem Path.retarget (p : Path X Y n g m) (hz : Z%2=1)
    (he : Y ≡ Z [MOD 3^n]) : ∃ W, Path W Z n g m := by
  induction p generalizing Z with
  | nil => exact ⟨Z,.nil Z hz⟩
  | @snoc y z n a g m p _ ha hw ih =>
    obtain ⟨hl,hv⟩ := step_legal ha hw
    have hs := prev_mod he hl
    rw [hv] at hs
    obtain ⟨ho,he'⟩ := legal_step ((legal_iff_of_mod he a).mp hl)
    obtain ⟨w,h⟩ := ih ho hs
    exact ⟨w,h.snoc hz ha he'⟩

namespace Examples
open Starts

lemma FirstGain.change (h : FirstGain n Y g m) (hy : Y%2=1) (e : Y ≡ Z [MOD 3^n]) :
    FirstGain n Z g m := by
  intro w k f b hw hk
  obtain ⟨x,hx⟩ := hw.retarget hy (e.symm.of_dvd (pow_dvd_pow _ hk))
  exact h hx hk

/-- Multiplying an inverse slope by 3^n gives an integer, also for a
competitor at a smaller depth. -/
lemma denominator (p : Path W Y k f b) (hk : k ≤ n) :
    ∃ F : ℕ, 0 < F ∧ (F:ℝ)*f = 3^n := by
  obtain ⟨d,_,_,hf,_⟩ := p.encode
  refine ⟨2^d*3^(n-k),by positivity,?_⟩
  rw [hf,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  field_simp
  rw [← pow_add]
  congr 1
  omega

lemma slope_gap {D F : ℕ} (p : Path X Y n g m) (q : Path W Y k f b)
    (hd : (D:ℝ)*g = 3^n) (hf : (F:ℝ)*f = 3^n) :
    f < g ↔ D < F := by
  have h : (0:ℝ) < D := pos_of_mul_pos_left (by rw [hd]; positivity) p.gain_pos.le
  rw [← mul_lt_mul_iff_right₀ h,hd,← hf,mul_lt_mul_iff_left₀ q.gain_pos]
  exact Nat.cast_lt

lemma start_gap {D F j : ℕ} {u : ℝ} (p : Path X Y j g m) (q : Path W Y k f b)
    (hd : (D:ℝ)*g = 3^n) (hf : (F:ℝ)*f = 3^n) (hb : b < u)
    (hy : ((D:ℝ)+1)*u ≤ Y) (h : D < F) : X < W := by
  have ha := p.affine
  have hc := q.affine
  have h₁ : (3:ℝ)^n*X ≤ D*Y := by
    rw [← hd,mul_assoc,ha]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right p.intercept.1) (by positivity)
  have h₂ : ((F:ℝ)*((Y:ℝ)-b)) = (3:ℝ)^n*W := by
    rw [← hf,mul_assoc,hc,add_sub_cancel_right]
  have h₃ : (D:ℝ)+1 ≤ F := by exact_mod_cast h
  have h₄ : 0 ≤ (Y:ℝ)-b := by rw [hc,add_sub_cancel_right]; exact mul_nonneg q.gain_pos.le (by positivity)
  suffices (3:ℝ)^n*X < (3:ℝ)^n*W by
    exact_mod_cast (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 3^n)).mp this
  apply lt_of_le_of_lt h₁
  rw [← h₂]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right h₃ h₄)
  linarith only [hy,mul_lt_mul_of_pos_left hb (by positivity : (0:ℝ) < D+1)]

/-- All competitors, with no upper bound on their durations, are compared
simultaneously. Ties of gains are resolved by the intercept. -/
theorem large_endpoint (p : Path X Y n g m)
    (hy : ((2:ℝ)^time n X + 1)*(3/2:ℝ)^n ≤ Y) :
    FirstGain n Y g m ↔ ∀ ⦃W k : ℕ⦄ ⦃f b : ℝ⦄, Path W Y k f b → k ≤ n → X ≤ W := by
  let D := 2^time n X
  have hd : (D:ℝ)*g = 3^n := by
    obtain ⟨_,h,_⟩ := actual_data p
    rw [← h,actual_growth p.start_odd]
    simp only [D,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have ht : ((D:ℝ)+1)*(3/2:ℝ)^n ≤ Y := by simpa [D] using hy
  have same {W k : ℕ} {f b : ℝ} (q : Path W Y k f b) (he : f = g) :
      X ≤ W ↔ b ≤ m := by
    have hu := q.affine
    rw [he] at hu
    rw [← Nat.cast_le (α := ℝ),← mul_le_mul_iff_right₀ p.gain_pos]
    constructor <;> intro h <;> linarith only [p.affine,hu,h]
  constructor
  · intro h W k f b q hk
    rcases h q hk with h₁|⟨h₁,h₂⟩
    · obtain ⟨F,_,hf⟩ := denominator q hk
      have hu := pow_le_pow_right₀ (show (1:ℝ) ≤ 3/2 by norm_num) hk
      exact (start_gap p q hd hf (by linarith only [hu,q.intercept.2]) ht
        ((slope_gap p q hd hf).mp h₁)).le
    exact (same q h₁).mpr h₂
  intro h W k f b q hk
  rcases lt_trichotomy f g with h₁|h₁|h₁
  · exact .inl h₁
  · exact .inr ⟨h₁,(same q h₁).mp (h q hk)⟩
  obtain ⟨F,hF,hf⟩ := denominator q hk
  have hl : F < D := by
    have hf' : (0:ℝ) < F := by exact_mod_cast hF
    have h₂ := mul_lt_mul_of_pos_left h₁ hf'
    rw [hf,← hd,mul_lt_mul_iff_left₀ p.gain_pos] at h₂
    exact_mod_cast h₂
  have ht' := le_trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (show (F:ℝ) ≤ D by exact_mod_cast hl.le) 1) (by positivity)) ht
  exact False.elim ((not_lt_of_ge (h q hk)) (start_gap q p hf hd
    (by linarith only [p.intercept.2]) ht' hl))

/-- The criterion at one endpoint fixes the minimum-start comparison
at every sufficiently large odd lift of its class. -/
theorem uniform_order (p : Path X Y n g m) (hz : Z%2=1) (e : Y ≡ Z [MOD 3^n])
    (hy : ((2:ℝ)^time n X + 1)*(3/2:ℝ)^n ≤ Z) :
    ∃ V, Path V Z n g m ∧
      (FirstGain n Y g m ↔
        ∀ ⦃W k : ℕ⦄ ⦃f b : ℝ⦄, Path W Z k f b → k ≤ n → V ≤ W) := by
  obtain ⟨V,q⟩ := p.retarget hz e
  have hd (x y : ℕ) (a : Path x y n g m) : (2:ℝ)^time n x * g = 3^n := by
    rw [← (actual_data a).2.1,actual_growth a.start_odd]
    field_simp
  have ht := mul_right_cancel₀ p.gain_pos.ne' ((hd X Y p).trans (hd V Z q).symm)
  rw [ht] at hy
  refine ⟨V,q,?_,?_⟩
  · exact fun h => (large_endpoint q hy).mp (h.change p.end_odd e)
  exact fun h => ((large_endpoint q hy).mpr h).change hz e.symm

end Examples

end
end Collatz.B2
