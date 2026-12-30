module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.Nat.Choose.Sum

/-! Coefficient size of arbitrary nonzero integral divisors. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

def coeffSize (P : ℤ[X]) : ℤ := ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i|

theorem coeffSize_nonneg (P : ℤ[X]) : 0 ≤ coeffSize P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeffSize_ofFn {n : ℕ} (c : Fin n → ℤ) :
    coeffSize (ofFn n c) = ∑ j, |c j| := by
  by_cases hn : n = 0
  · subst n; simp [coeffSize]
  let f : ℕ → ℤ → ℤ := fun _ a => |a|
  have hf : ∀ i, f i 0 = 0 := by simp [f]
  rw [coeffSize, ← sum_over_range _ hf, sum_over_range' _ hf n (ofFn_natDegree_lt (by omega) c),
    ← Fin.sum_univ_eq_sum_range (fun i => f i ((ofFn n c).coeff i))]
  exact Finset.sum_congr rfl fun i _ => by simp [f, i.isLt]

private theorem intComplex_isometry : Isometry (Int.castRingHom ℂ) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  change ‖((x-y:ℤ) : ℂ)‖ = ‖x-y‖
  rw [Complex.norm_intCast, Int.norm_eq_abs]

theorem coeffSize_factor {G W : ℤ[X]} (h : G ∣ W) (hn : W ≠ 0) :
    coeffSize G ≤ 2^G.natDegree * coeffSize W := by
  let v := Int.castRingHom ℂ
  have hv : Isometry v := intComplex_isometry
  have hl : G.mapMahlerMeasure v ≤ W.mapMahlerMeasure v := by
    obtain ⟨F,rfl⟩ := h
    have hf := leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul hn)
    have ho : (1:ℝ) ≤ ‖F.leadingCoeff‖ := by
      rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hf
    rw [mapMahlerMeasure_mul]
    exact le_mul_of_one_le_right (mapMahlerMeasure_nonneg _ _)
      (ho.trans (leadingCoeff_le_mapMahlerMeasure F v hv))
  have upper : W.mapMahlerMeasure v ≤ (coeffSize W:ℝ) := by
    apply (W.mapMahlerMeasure_le_sum_norm_coeff v hv).trans_eq
    rw [Polynomial.sum_over_range _ (by simp), coeffSize]
    simp only [Int.cast_sum, Int.cast_abs, Int.norm_eq_abs]
  have low : (coeffSize G:ℝ) ≤ 2^G.natDegree * G.mapMahlerMeasure v := by
    rw [coeffSize, Int.cast_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range (G.natDegree+1),
          (G.natDegree.choose i:ℝ) * G.mapMahlerMeasure v := by
        refine Finset.sum_le_sum ?_
        intro j _
        simpa only [Int.norm_eq_abs, Int.cast_abs] using
          norm_coeff_le_choose_mul_mapMahlerMeasure v hv j G
      _ = _ := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        rfl
  have hfin := low.trans (mul_le_mul_of_nonneg_left (hl.trans upper) (by positivity))
  exact_mod_cast hfin

end
end CollatzRank
