module
public import Crossings.Finite.Lift
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators

/-! A grid of bounded witnesses for §5.2. An active position can be
detected after changing only its coordinates. This avoids expanding
a product with repeated terms when moving the earlier observations. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

variable {ι κ : Type*} {d M : ℕ} {P : Finset Nat.Primes}

section
open Polynomial
theorem Test.replace_one (T : Test d M P ι) (Y : ι → ℂ) (nz : T.value Y ≠ 0) (a : ι) :
    ∃ t : Fin (d+1), T.value (fun i => if i = a then (t.val : ℂ) else Y i) ≠ 0 := by
  let f : ι → ℂ[X] := fun i => if i = a then X else C (Y i)
  let F := ∑ j, C (T.sa j) * ∏ l, (T.var j l).elim 1 f
  have deg : natDegree F ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin d, (1:ℕ) := by
        apply Finset.sum_le_sum
        intro l _
        cases T.var j l with
        | none => simp
        | some i =>
          change natDegree (f i) ≤ 1
          unfold f
          split <;> simp
      _ = d := by simp
  have ev (z : ℂ) : eval z F = T.value (fun i => if i = a then z else Y i) := by
    unfold F Test.value
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_mul,eval_C,eval_prod]
    apply congrArg₂ (· * ·) rfl
    apply Finset.prod_congr rfl
    intro l _
    cases T.var j l with
    | none => simp
    | some i =>
      change eval z (f i) = _
      unfold f
      by_cases h : i=a <;> simp [h]
  by_contra! all
  have eq := eq_zero_of_natDegree_lt_card_of_eval_eq_zero F
    (f:=fun t : Fin (d+1) => (t.val:ℂ))
    (by intro i j h; change (i.val:ℂ) = (j.val:ℂ) at h; exact Fin.ext (by exact_mod_cast h))
    (fun t => (ev _).trans (all t)) (by simpa using Nat.lt_succ_of_le deg)
  have same : (fun i => if i = a then Y a else Y i) = Y := by
    funext i
    split <;> simp_all only
  apply nz
  simpa only [eq,eval_zero,same] using (ev (Y a)).symm

/-- Choose a nonzero value on the same finite integer grid, independently
of all coefficients and of the specialized common parameters. -/
theorem Test.grid_witness [Finite ι] (T : Test d M P ι) (nz : ∃ Y, T.value Y ≠ 0) :
    ∃ Z : ι → Fin (d+1), T.value (fun i => ((Z i).val:ℂ)) ≠ 0 := by
  have fill (s : Finset ι) :
      ∃ Y, T.value Y ≠ 0 ∧ ∀ i ∈ s, ∃ t : Fin (d+1), Y i = (t.val:ℂ) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨Y,h⟩ := nz
      exact ⟨Y,h, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨Y,h,hs⟩ := ih
      obtain ⟨t,ht⟩ := T.replace_one Y h a
      refine ⟨_,ht,?_⟩
      intro i hi
      by_cases e : i = a
      · exact ⟨t,ite_eq_left e⟩
      simpa only [ite_eq_right e] using hs i ((Finset.mem_insert.mp hi).resolve_left e)
  let _ := Fintype.ofFinite ι
  obtain ⟨Y,h,hs⟩ := fill Finset.univ
  choose Z hz using fun i => hs i (mem_univ i)
  exact ⟨Z,by simpa only [← funext hz] using h⟩
end

section
open MvPolynomial
variable {U : Ultrafilter ℕ} {R : Subfield (Sky U)} {B : ℕ → Finset ℂ} {h : ℕ → ℝ}

/-- Vanishing at the active coordinates persists under arbitrary changes
if those coordinates are independent over all the fixed entries. -/
theorem active_substitution {Y Z : ι → Sky U} (A : κ → ι)
    (fixed : ∀ i ∉ Set.range A, Y i = Z i ∧ Y i ∈ R)
    (ai : AlgebraicIndependent R (Y ∘ A))
    (p : MvPolynomial ι R) (ev : aeval Y p = 0) : aeval Z p = 0 := by
  let f : ι → MvPolynomial κ R := fun i =>
    if hi : i ∈ Set.range A then X hi.choose else C ⟨Y i,(fixed i hi).2⟩
  have eq (v : ι → Sky U) (hv : ∀ i ∉ Set.range A, Y i = v i) :
      (aeval (R := R) (v ∘ A)).comp (aeval f) = aeval v := by
    ext i : 1
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    unfold f
    by_cases hi : i ∈ Set.range A
    · rw [dite_eq_left hi,aeval_X,Function.comp_apply,hi.choose_spec]
    · rw [dite_eq_right hi,aeval_C]
      exact hv i hi
  have e : (aeval f) p = 0 := (algebraicIndependent_iff_injective_aeval.mp ai) (by
    rw [map_zero,← AlgHom.comp_apply,eq Y (fun _ _ => rfl)]
    exact ev)
  rw [← eq Z (fun i hi => (fixed i hi).1),AlgHom.comp_apply,e,map_zero]

theorem Allowed.active [Finite ι] (a : Allowed U R P B h)
    (T : ℕ → Test d M P ι) (ht : ∀ᶠ n in (U : Filter ℕ), (T n).admits (B n) (h n))
    {Y Z : ℕ → ι → ℂ}
    (ev : ∀ᶠ n in (U : Filter ℕ), (T n).value (Y n) = 0)
    (nz : ∀ᶠ n in (U : Filter ℕ), (T n).value (Z n) ≠ 0)
    (A : κ → ι)
    (fixed : ∀ i ∉ Set.range A, (∀ᶠ n in (U : Filter ℕ), Y n i = Z n i) ∧
      up U (fun n => Y n i) ∈ R) :
    ¬ AlgebraicIndependent R (fun j => up U (fun n => Y n (A j))) := by
  obtain ⟨p,hp⟩ := Test.poly_lift a T ht
  intro ai
  apply up_ne.mpr nz
  rw [← hp]
  apply active_substitution (Y := fun i => up U fun n => Y n i) A
    (fun i hi => ⟨up_eq.mpr (fixed i hi).1,(fixed i hi).2⟩) ai
  rw [hp,up_zero.mpr ev]
end

end Finite
end Crossings
