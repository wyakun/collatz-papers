module

public import Collatz.Separation.External
public import Collatz.Subspace.External
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Tactic.GCongr

/-!
# Equivalent statements of the two external inputs

The two equivalences below are proved without taking either input as a
hypothesis. They do not prove the theorems on either side. The second
uses the usual rational p-adic norms and a finite set of rational slopes,
before clearing the denominators of those slopes or choosing divisors.
-/

@[expose] public section

namespace Collatz.Separation.External

/-- The inclusive height threshold in Bondareva, Luchin and Salikhov,
Theorem 1, p. 18, can be used in place of the strict threshold. -/
theorem bls_threshold : BLS ↔
    ∃ H₀ : ℕ, 0 < H₀ ∧ ∀ a b c : ℤ, H₀ ≤ max a.natAbs b.natAbs →
      ((max a.natAbs b.natAbs : ℕ) : ℝ)^(-(4.116201:ℝ)) <
        |a*Real.log 2 + b*Real.log 3 + c| := by
  constructor
  · rintro ⟨H,hH⟩
    exact ⟨H+1,Nat.succ_pos H,fun a b c h => hH a b c h⟩
  rintro ⟨H,_,hH⟩
  exact ⟨H,fun a b c h => hH a b c h.le⟩

end Collatz.Separation.External

namespace Collatz.Subspace.External

noncomputable section

variable {x y : ℤ} {r : ℕ}

/-- Product of the two forms at each of the places infinity, 2 and 3. -/
def placeProduct (x y : ℤ) : ℝ :=
  |(x:ℝ)| * |(x:ℝ)-y| *
    (padicNorm 2 (x:ℚ) : ℝ) * (padicNorm 2 (y:ℚ) : ℝ) *
    (padicNorm 3 (x:ℚ) : ℝ) * (padicNorm 3 (y:ℚ) : ℝ)

/-- Product of the full 2- and 3-parts of the two coordinates. -/
def primeParts (x y : ℤ) : ℤ :=
  2^padicValInt 2 x * 3^padicValInt 3 x * 2^padicValInt 2 y * 3^padicValInt 3 y

lemma norm_of_integer (p : ℕ) (hx : x ≠ 0) :
    (padicNorm p (x:ℚ) : ℝ) = ((p:ℝ)^padicValInt p x)⁻¹ := by
  have hq : (x:ℚ) ≠ 0 := by exact_mod_cast hx
  rw [padicNorm.eq_zpow_of_ne_zero hq,padicValRat.of_int,zpow_neg,zpow_natCast]
  push_cast
  rfl

lemma product_eq (hx : x ≠ 0) (hy : y ≠ 0) :
    placeProduct x y = ((|x| * |x-y| : ℤ) : ℝ) / primeParts x y := by
  unfold placeProduct primeParts
  rw [norm_of_integer 2 hx,norm_of_integer 2 hy,norm_of_integer 3 hx,norm_of_integer 3 hy]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma power_test {a b H : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hH : 0 < H) (hr : 0 < r) :
    a/b ≤ H^(-(1:ℝ)/r) ↔ a^r * H ≤ b^r := by
  have hr' : (r:ℝ) ≠ 0 := by positivity
  rw [← pow_le_pow_iff_left₀ (div_nonneg ha hb.le) (Real.rpow_nonneg hH.le _) hr.ne',
    div_pow,← Real.rpow_mul_natCast hH.le,div_mul_cancel₀ _ hr',Real.rpow_neg_one,
    ← one_div,div_le_div_iff₀ (pow_pos hb r) hH,one_mul]

lemma places_iff (hr : 0 < r) (hx : x ≠ 0) (hy : y ≠ 0) :
    placeProduct x y ≤ (max |(x:ℝ)| |(y:ℝ)|)^(-(1:ℝ)/r) ↔
      (|x| * |x-y|)^r * height x y ≤ (primeParts x y)^r := by
  have hH : 0 < height x y := (abs_pos.mpr hx).trans_le (le_max_left _ _)
  have hb : 0 < primeParts x y := by unfold primeParts; positivity
  have hc : max |(x:ℝ)| |(y:ℝ)| = (height x y:ℝ) := by
    rw [height,Int.cast_max,Int.cast_abs,Int.cast_abs]
  rw [product_eq hx hy,hc,power_test (by positivity) (by positivity) (by positivity) hr]
  norm_cast

lemma parts_bound (hx : x ≠ 0) (hy : y ≠ 0) {i j k l : ℕ}
    (hi : (2:ℤ)^i ∣ x) (hj : (3:ℤ)^j ∣ x) (hk : (2:ℤ)^k ∣ y) (hl : (3:ℤ)^l ∣ y) :
    (2:ℤ)^i * 3^j * 2^k * 3^l ≤ primeParts x y := by
  have h₂x := ((padicValInt_dvd_iff (p := 2) i x).mp hi).resolve_left hx
  have h₃x := ((padicValInt_dvd_iff (p := 3) j x).mp hj).resolve_left hx
  have h₂y := ((padicValInt_dvd_iff (p := 2) k y).mp hk).resolve_left hy
  have h₃y := ((padicValInt_dvd_iff (p := 3) l y).mp hl).resolve_left hy
  unfold primeParts
  gcongr <;> norm_num

/-- Schlickewei's theorem as in Bilu, Theorem 2.3, p. 4, with exponent
1/r, restricted to distinct nonzero integer coordinates. On this domain
the exceptional rational lines are equivalently finitely many slopes x/y.
This equivalence proves the passage to the exact input of Lemma 6.1. -/
theorem schlickewei23_product : Schlickewei23 ↔
    ∀ r : ℕ, 0 < r → ∃ slopes : Finset ℚ,
      ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → x ≠ y →
      placeProduct x y ≤ (max |(x:ℝ)| |(y:ℝ)|)^(-(1:ℝ)/r) →
      (x:ℚ)/y ∈ slopes := by
  constructor
  · intro h r hr
    obtain ⟨lines,hL⟩ := h r hr
    refine ⟨lines.image (fun w => (w.2:ℚ)/w.1),?_⟩
    intro x y hx hy hne hprod
    have htest := (places_iff hr hx hy).mp hprod
    obtain ⟨w,hw,ha,_,he⟩ := hL x y hx hy hne
      (padicValInt 2 x) (padicValInt 3 x) (padicValInt 2 y) (padicValInt 3 y)
      (padicValInt_dvd (p := 2) x) (padicValInt_dvd (p := 3) x)
      (padicValInt_dvd (p := 2) y) (padicValInt_dvd (p := 3) y) htest
    refine Finset.mem_image.mpr ⟨w,hw,?_⟩
    apply (div_eq_div_iff (by exact_mod_cast ha : (w.1:ℚ) ≠ 0)
      (by exact_mod_cast hy : (y:ℚ) ≠ 0)).mpr
    rw [mul_comm (x:ℚ)]
    exact_mod_cast he.symm
  intro h r hr
  obtain ⟨slopes,hs⟩ := h r hr
  refine ⟨slopes.image (fun q => ((q.den:ℤ),q.num)),?_⟩
  intro x y hx hy hne i j k l hi hj hk hl hh
  have htest := hh.trans (pow_le_pow_left₀ (by positivity) (parts_bound hx hy hi hj hk hl) r)
  let q : ℚ := (x:ℚ)/y
  have hq : q ∈ slopes := hs x y hx hy hne ((places_iff hr hx hy).mpr htest)
  have hy' : (y:ℚ) ≠ 0 := by exact_mod_cast hy
  have hq' : q ≠ 0 := div_ne_zero (by exact_mod_cast hx) hy'
  have hd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨((q.den:ℤ),q.num),Finset.mem_image.mpr ⟨q,hq,rfl⟩,
    (by exact_mod_cast q.den_ne_zero : (q.den:ℤ) ≠ 0),Rat.num_ne_zero.mpr hq',?_⟩
  have eq := (div_eq_div_iff hd hy').mp (show (q.num:ℚ)/q.den = (x:ℚ)/y from q.num_div_den)
  rw [mul_comm (x:ℚ)] at eq
  change (q.den:ℤ)*x = q.num*y
  exact_mod_cast eq.symm

end

end Collatz.Subspace.External
