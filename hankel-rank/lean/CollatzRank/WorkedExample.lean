module

public import CollatzRank.PeriodTest
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The example with x = 3. To evaluate the leading determinants, remove
one initial term at a time by a row operation and a cofactor expansion. -/

@[expose] public section
namespace CollatzRank

open Polynomial Matrix
noncomputable section

variable {u : ℕ → ℚ} {c : ℚ}

/-- A geometric tail leaves only the first entry in the new last row. -/
theorem transient_det {t a n p : ℕ} (hp : 0 < p) (hn : n = a+p)
    (h : ∀ i, t+a < i → u (i+p) = c*u i) :
    (squareAt u (n+1) t).det = (-1:ℚ)^n * (u (t+n)-c*u (t+a)) *
      (squareAt u n (t+1)).det := by
  let A := squareAt u (n+1) t
  let r : Fin (n+1) := ⟨a, by omega⟩
  let s := Fin.last n
  have hs : s ≠ r := by
    intro he
    have : n = a := congrArg Fin.val he
    omega
  let B := A.updateRow s (A s + (-c) • A r)
  have hB (j : Fin (n+1)) : B s j = u (t+(n+j.val))-c*u (t+(a+j.val)) := by
    simp only [B,updateRow_apply,ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      A,s,r,squareAt_apply,Fin.val_last,neg_mul,sub_eq_add_neg]
  have hminor : B.submatrix s.succAbove (0 : Fin (n+1)).succAbove = squareAt u n (t+1) := by
    ext i j
    simp only [s,Fin.succAbove_last,Fin.succAbove_zero,submatrix_apply,B,
      updateRow_apply,Fin.castSucc_ne_last,ite_false,A,squareAt_apply,Fin.val_castSucc,Fin.val_succ]
    congr 1
    omega
  have he : B.det = A.det := det_updateRow_add_smul_self A hs (-c)
  change A.det = _
  rw [← he,det_succ_row B s,Finset.sum_eq_single (0 : Fin (n+1))]
  · rw [hminor,hB]
    simp only [s,Fin.val_last,Fin.val_zero,Nat.add_zero]
  · intro j _ hj
    have hpos : 0 < j.val := by
      by_contra! h'
      exact hj (Fin.ext (show j.val = 0 by omega))
    rw [hB,show t+(n+j.val) = t+(a+j.val)+p by omega,h _ (by omega),sub_self,mul_zero,zero_mul]
  · simp

theorem six_det (h : act (X^4*(X^2-C c)) u = 0) :
    (squareAt u 6 0).det = (u 5-c*u 3)^4 * (u 4*u 6-u 5^2) := by
  have hh (i : ℕ) (hi : 3 < i) : u (i+2) = c*u i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    have he := congrFun h j
    rw [act_period,Pi.zero_apply,sub_eq_zero,show 4+2+j = 4+j+2 by omega] at he
    exact he
  rw [transient_det (t := 0) (a := 3) (n := 5) (p := 2) (by decide) rfl hh,
      transient_det (t := 1) (a := 2) (n := 4) (p := 2) (by decide) rfl hh,
      transient_det (t := 2) (a := 1) (n := 3) (p := 2) (by decide) rfl hh,
      transient_det (t := 3) (a := 0) (n := 2) (p := 2) (by decide) rfl hh,
      det_fin_two]
  norm_num [squareAt_apply,Fin.val_one]
  ring

theorem six_rank (h : act (X^4*(X^2-C c)) u = 0) (hdet : (squareAt u 6 0).det ≠ 0) :
    LeastFilter u (X^4*(X^2-C c)) ∧ ∀ L, 12 ≤ L → centralRank u L = 6 := by
  have hunit : IsUnit (squareAt u 6 0) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hs : centralRank u 11 = 6 := by
    have he : squareAt u 6 0 = hankel u 6 6 := by ext i j; simp [squareAt]
    have hh := rank_of_isUnit _ hunit
    rw [he,Fintype.card_fin] at hh
    exact hh
  let P := X^4*(X^2-C c)
  have hm : P.Monic := (monic_X_pow _).mul (monic_X_pow_sub_C _ (by decide))
  have hk : P.natDegree = 6 := by
    rw [show P = X^4*(X^2-C c) from rfl,natDegree_mul (by simp)
      (monic_X_pow_sub_C c (by decide : 2 ≠ 0)).ne_zero,natDegree_X_pow,natDegree_X_pow_sub_C]
  obtain ⟨R,hR⟩ := least_filter_exists hm.ne_zero h
  obtain ⟨Q,hQ,hq,_⟩ := hR.normalize
  have hle := hq.rank_le 11
  rw [hs] at hle
  have he := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hQ (hq.divides _ h)
    (hk.le.trans hle)
  change P = Q*C P.leadingCoeff at he
  rw [hm.leadingCoeff,map_one,mul_one] at he
  rw [← he] at hq
  exact ⟨hq,fun _ hL => (hq.rank_eq (by omega)).trans hk⟩


theorem three_return : FirstReturn 3 4 2 := by
  have h : PeriodFrom 3 4 2 := return_period (by decide)
  obtain ⟨a,p,hf⟩ := FirstReturn.of_periodic ⟨4,2,by decide,h⟩
  obtain ⟨ha,hd⟩ := hf.least 4 2 (by decide) h
  have hp := hf.pos
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hn : p ≠ 1 := fun he => not_fixed (by decide : (0:ℤ) < 3) a (he ▸ hf.period)
  have he : p = 2 := by omega
  subst p
  have he : a = 4 := by
    by_contra hne
    have h₃ := hf.period (3-a)
    rw [show a+2+(3-a) = 5 by omega,show a+(3-a) = 3 by omega] at h₃
    exact absurd h₃ (by decide)
  rwa [he] at hf

theorem three_states :
    let v := fun i => (orbit 3 i:ℚ)
    (squareAt v 6 0).det = 3^5 ∧ LeastFilter v (X^4*(X^2-C 1)) ∧
      ∀ L, 12 ≤ L → centralRank v L = 6 := by
  intro v
  have hs := state_binomial three_return.period
  have hd : (squareAt v 6 0).det = 3^5 := by
    unfold v
    rw [six_det hs]
    norm_num [orbit]
  exact ⟨hd,six_rank hs (by rw [hd]; norm_num)⟩

theorem three_tables (o : Bool) :
    let v := fun i => (table 3 o i:ℚ)
    (squareAt v 6 0).det = (if o then -(3^18) else 3^19) ∧
      LeastFilter v (X^4*(X^2-C 3)) ∧ ∀ L, 12 ≤ L → centralRank v L = 6 := by
  intro v
  have hs := table_binomial_exact o three_return.period
  rw [show cycleEvens 3 4 2 = 1 by decide,pow_one] at hs
  have hd : (squareAt v 6 0).det = (if o then -(3^18) else 3^19) := by
    unfold v
    rw [six_det hs]
    cases o <;> norm_num [table,scale3,evenCount,orbit]
  exact ⟨hd,six_rank hs (by rw [hd]; cases o <;> norm_num)⟩

theorem three_tests :
    quadLength 6 = 27 ∧ (3+1:ℤ)*3^(6-1:ℕ) < 2^(27-6+1:ℕ) ∧
      (3+1:ℤ)*5^6 < 2^(27-6:ℕ) ∧ stateRank 3 27 = 6 ∧ ∀ o, tableRank 3 o 27 = 6 :=
  ⟨by decide,by decide,by decide,three_states.2.2 28 (by decide),
    fun o => (three_tables o).2.2 27 (by decide)⟩

theorem three_samples :
    let t : ℕ → ℕ := fun i => if i ≤ 1 then i else 2*i+1
    (List.range 10).filter (fun i => orbit 3 i % 2 != 0) = (List.range 5).map t ∧
    (List.range 5).map t = [0,1,5,7,9] ∧
    (List.range 5).map (fun i => orbit 3 (t i)) = [3,5,1,1,1] ∧
    8 ∉ (List.range 5).map (fun i => orbit 3 (t i)) ∧
    (squareAt (fun i => (orbit 3 (t i):ℚ)) 3 0).det = -16 ∧
      IsGreatest (orbit 3 '' Set.Iic (t 4)) 8 := by
  intro t
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · rw [det_fin_three]
    norm_num [squareAt_apply,Fin.val_one,Fin.val_two,t,orbit]
  · refine ⟨⟨2,by decide,by decide⟩,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    change j ≤ 9 at hj
    interval_cases j <;> decide

end
end CollatzRank
