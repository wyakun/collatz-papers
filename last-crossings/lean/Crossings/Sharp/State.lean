module
public import Crossings.Sharp.StateAI
public import Crossings.Sharp.StateLift
public import Crossings.Sharp.StateExpansion
public import Crossings.Observations

/-! At most three state terms, with no common parameters. No bound on
the integer exponents of the primes in the test is imposed. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Filter Arithmetic External Parameters Crossings.Finite
open scoped Classical

variable {U : Ultrafilter ℕ} {M d k : ℕ}

section
variable {E ι : Type*} [Field E] {F : Subfield E}

/-- With at most three active positions, a partition with no singleton
has just one class. Inactive positions, including padding, are ignored. -/
theorem three_ratios (hM : M ≤ 3) {active : Fin M → Prop} {z : Fin M → E}
    (hz : ∀ i, z i ≠ 0)
    (partner : ∀ i, active i → ∃ j, j ≠ i ∧ active j ∧ z j / z i ∈ F)
    {i j : Fin M} (hi : active i) (hj : active j) : z j / z i ∈ F := by
  obtain ⟨a,ai,_,ha⟩ := partner i hi
  obtain ⟨b,bj,_,hb⟩ := partner j hj
  by_contra no
  have ij : i ≠ j := by
    rintro rfl
    exact no (by rw [div_self (hz _)]; exact F.one_mem)
  have ib : i ≠ b := by
    rintro rfl
    exact no (by simpa only [inv_div] using F.inv_mem hb)
  have aj : a ≠ j := by rintro rfl; exact no ha
  have ab : a ≠ b := by
    rintro rfl
    exact no (by simpa only [div_div_div_cancel_left₀ _ _ (hz a)] using F.div_mem ha hb)
  have card : ({i,a,j,b} : Finset (Fin M)).card = 4 := by
    simp [ai.symm,ij,ib,aj,ab,bj.symm]
  have h := Finset.card_le_univ ({i,a,j,b} : Finset (Fin M))
  rw [card,Fintype.card_fin] at h
  omega

open MvPolynomial in
/-- Once all coefficients are in one scalar multiple of F, evaluation at
an independent family detects any nonzero specialized test. -/
theorem eval_of_common_scalar {Y : ι → E} (hi : AlgebraicIndependent F Y)
    {c : Fin M → E} {v : Fin M → Fin d → Option ι}
    (q : E) (nq : q ≠ 0) (hc : ∀ i, c i / q ∈ F)
    (h : ∑ i, c i * ∏ j, (v i j).elim 1 Y = 0) (Z : ι → E) :
    ∑ i, c i * ∏ j, (v i j).elim 1 Z = 0 := by
  let a (i : Fin M) : F := ⟨c i/q,hc i⟩
  let f : MvPolynomial ι F :=
    ∑ i, C (a i) * ∏ j, (v i j).elim 1 X
  have ev (W : ι → E) :
      q * aeval W f = ∑ i, c i * ∏ j, (v i j).elim 1 W := by
    unfold f
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,aeval_C,← mul_assoc,map_prod]
    refine congrArg₂ (· * ·) ?_ <| Finset.prod_congr rfl fun j _ => ?_
    · exact mul_div_cancel₀ _ nq
    · cases v i j with
      | none => exact map_one _
      | some i => exact aeval_X _ _
  have z : f = 0 := by
    apply algebraicIndependent_iff_injective_aeval.mp hi
    rw [map_zero]
    exact (mul_eq_zero.mp ((ev Y).trans h)).resolve_left nq
  rw [← ev,z,map_zero,mul_zero]
end

/-- Typical translated prime products pass all state tests of the given
degree and at most three terms. The extra prime need only be absent from
the test list and have positive normalized weight in every V. -/
theorem state_pass (input : Schlickewei) (s : Scale U)
    {P : Finset Pr} {p : Pr} {h : ℕ → ℝ} (hM : M ≤ 3) (hp : p ∉ P)
    (hh : s.Rate h 0) {Y : ℕ → Fin k → ℂ} (V : Fin k → s.L) (r : Fin k → s.K)
    (hr : ∀ i, r i ≠ 0) (hV : ∀ i, Pure (insert p P) (V i).val)
    (hw : ∀ i, 0 < s.w (some p) (V i))
    (hi : LinearIndependent ℚ (fun i => s.w v2 (V i)))
    (hy : ∀ i, up U (fun n => Y n i) = inc U (V i + (r i).val).val) :
    ∀ᶠ n in (U : Filter ℕ), ¬ Bad d M P ∅ (h n) (Y n) := by
  by_contra bad
  obtain ⟨c,z,v,Z,hz,ev,nz⟩ := bad_lift s hh
    ((not_eventually.mp bad).eventually.mono fun _ h => not_not.mp h)
  rw [funext hy] at ev
  have eq : ∑ i, (c i).val.val * z i *
      (∏ j, (v i j).elim 1 (fun t => (V t + (r t).val).val)) = 0 := by
    apply (inc U).injective
    rw [map_sum,map_zero,← ev]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,map_prod]
    refine congrArg₂ (· * ·) rfl <| Finset.prod_congr rfl fun j _ => ?_
    cases v i j with
    | none => exact map_one _
    | some _ => rfl
  have partner := state_partner s r input hp hr hV hw hz eq
  have active : ∃ i, c i ≠ 0 := by
    by_contra! no
    exact nz (by simp [no])
  obtain ⟨i,ci⟩ := active
  have ratio (j) (cj : c j ≠ 0) : z j / z i ∈ s.small :=
    three_ratios hM (active := fun l => c l ≠ 0) (fun l => (hz l).nz) partner ci cj
  have mem (j) : inc U ((c j).val.val * z j) / inc U (z i) ∈ tiny s := by
    rw [← map_div₀,mul_div_assoc]
    refine ⟨_,?_,rfl⟩
    by_cases e : c j = 0
    · simp [e]
    exact s.small.mul_mem (c j).property (ratio j e)
  have ai := ai_of_weight s V (fun j e => (hV j).nz (congrArg Subtype.val e)) hi
  have tr : AlgebraicIndependent s.K (fun j => V j + (r j).val) := by
    have g := affine_independent ai (fun _ => 1) r (fun _ => one_ne_zero)
    simp only [map_one,mul_one] at g
    exact g
  have li := (ai_map s.L.subtype).mpr tr
  rw [s.K_map] at li
  exact nz (eval_of_common_scalar ((ai_map (inc U)).mpr li) (inc U (z i))
    ((map_ne_zero _).mpr (hz i).nz) mem ev Z)

end Crossings.Sharp
