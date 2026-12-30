module

public import CollatzRank.SourceFilter
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A filter whose roots lie in a disc acts on a sequence of size A B^i
at cost A(B+M)^d at the first index, with no loss in the base. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

theorem complex_act_bound {p : ℂ[X]} (hp : ‖p.leadingCoeff‖ = 1)
    {A B M : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hr : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ M)
    {u : ℕ → ℂ} (hu : ∀ j ≤ p.natDegree, ‖u j‖ ≤ A * B^j) :
    ‖act p u 0‖ ≤ A*(B+M)^p.natDegree := by
  induction p using (measure (fun p : ℂ[X] => p.natDegree)).wf.induction generalizing A u with
  | h p ih =>
    by_cases he : p.natDegree = 0
    · have hl : p.leadingCoeff = p.coeff 0 := by rw [leadingCoeff, he]
      rw [hl] at hp
      have he' := hu 0 (by omega)
      rw [act_range p u 0 (show p.natDegree < 1 by omega),Finset.sum_range_one,
        he,pow_zero,norm_mul,hp,one_mul]
      exact he'
    have hn : p ≠ 0 := by intro h; simp [h] at he
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hn]; exact_mod_cast he)
    have hnorm := hr z hz
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hz
    subst p
    have hq₀ := right_ne_zero_of_mul hn
    have hx := left_ne_zero_of_mul hn
    rw [leadingCoeff_mul, (monic_X_sub_C z).leadingCoeff, one_mul] at hp
    rw [natDegree_mul hx hq₀,natDegree_X_sub_C] at hu ⊢
    have hdeg : q.natDegree < ((X-C z)*q).natDegree := by
      rw [natDegree_mul hx hq₀, natDegree_X_sub_C]; omega
    have hv : ∀ j ≤ q.natDegree, ‖act (X-C z) u j‖ ≤ A*(B+M)*B^j := by
      intro j hj
      have he' : act (X-C z) u j = u (j+1)-z*u j := by
        have h₀ : act (C z) u = z • u := by
          rw [act,aeval_C,Algebra.algebraMap_eq_smul_one]; rfl
        have h₁ : act (X-C z) u = act X u - act (C z) u := by
          rw [act,map_sub]; rfl
        have h₂ : act X u = forward ℂ u := by rw [act, aeval_X]
        rw [h₁,h₀,h₂]; rfl
      rw [he']
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      refine (add_le_add (hu (j+1) (by omega)) (mul_le_mul hnorm
        (hu j (by omega)) (norm_nonneg _) hm)).trans_eq ?_
      ring
    rw [mul_comm _ q, act_mul]
    apply (ih q hdeg hp (by positivity : 0 ≤ A*(B+M)) (fun w hw =>
        hr w (hw.dvd (dvd_mul_left _ _))) hv).trans_eq
    ring

end
end CollatzRank
