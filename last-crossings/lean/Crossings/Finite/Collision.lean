module
public import Crossings.Finite.Linear

/-! Two coordinates cannot share one rational parameter in a passing tuple.
Cross multiplication eliminates that parameter without any increase in the
height bound for the four rational coefficients. -/
@[expose] public section
noncomputable section
namespace Crossings.Finite
open Finset Function Geometry
open scoped Classical

variable {C : Format} {k x i j : ℕ} {h : ℝ} {P : Finset ℂ}

/-- The two prime-power factors are swapped, so neither needs to be divided
out of the rational coefficients. The test uses no parameter. -/
theorem FullFormat.four_terms (f : FullFormat C) (four : 4 ≤ C.M)
    {c d : ℚ} (hc : ratHeight c ≤ h) (hd : ratHeight d ≤ h)
    (l r : Fin k) (i u j v : ℕ) :
    ∃ T : Test C.d C.M C.P (Fin k), T.admits P h ∧ ∀ Y, T.value Y =
      (3:ℂ)^v / 2^j * (Y l - c) - (3:ℂ)^u / 2^i * (Y r - d) := by
  obtain ⟨e,he⟩ := f.primes i u
  obtain ⟨g,hg⟩ := f.primes j v
  let j₀ : Fin C.M := ⟨0,by omega⟩
  let j₁ : Fin C.M := ⟨1,by omega⟩
  let j₂ : Fin C.M := ⟨2,by omega⟩
  let j₃ : Fin C.M := ⟨3,by omega⟩
  let t : Fin C.d := ⟨0,f.degree⟩
  have n01 : j₀ ≠ j₁ := by simp [j₀,j₁]
  have n02 : j₀ ≠ j₂ := by simp [j₀,j₂]
  have n03 : j₀ ≠ j₃ := by simp [j₀,j₃]
  have n12 : j₁ ≠ j₂ := by simp [j₁,j₂]
  have n13 : j₁ ≠ j₃ := by simp [j₁,j₃]
  have n23 : j₂ ≠ j₃ := by simp [j₂,j₃]
  let T : Test C.d C.M C.P (Fin k) := {
    c := fun a => if a=j₀ then 1 else if a=j₁ then -1 else
      if a=j₂ then -c else if a=j₃ then d else 0
    exp := fun a => if a=j₀ ∨ a=j₂ then g else e
    par := fun _ _ => 1
    var := fun a b => if a=j₀ ∧ b=t then some l else
      if a=j₁ ∧ b=t then some r else none }
  have hp := (Arithmetic.ht_nonneg c).trans hc
  refine ⟨T,⟨?_,fun _ _ => Or.inl rfl⟩,?_⟩
  · intro a
    dsimp [T]
    split_ifs <;> simp [hp,hc,hd]
  · intro Y
    unfold Test.value
    rw [← sum_subset (s₁:={j₀,j₁,j₂,j₃}) (subset_univ _) (by
      intro a _ ha
      simp only [mem_insert,mem_singleton,not_or] at ha
      simp [T,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2])]
    rw [sum_insert (by simp [n01,n02,n03]),sum_insert (by simp [n12,n13]),
      sum_insert (by simpa using n23),sum_singleton]
    have vp (w : Fin k) : (∏ b, (if b=t then some w else none).elim (1:ℂ) Y) = Y w := by
      simp [apply_ite (fun z => Option.elim z (1:ℂ) Y)]
    simp only [T,n01,n02,n03,n12,n13,n23,n01.symm,n02.symm,n03.symm,n12.symm,
      n13.symm,n23.symm,ite_true,ite_false,eq_self,true_and,false_and,true_or,
      false_or,Rat.cast_one,Rat.cast_neg,prod_const_one,Option.elim_none,vp,he,hg]
    ring

/-- Eliminate a common witness for two distinct coordinates. -/
theorem FullFormat.bad_collision (f : FullFormat C) (four : 4 ≤ C.M)
    (Y : Fin k → ℂ) {l r : Fin k} (ne : l ≠ r) {z : ℚ}
    (yl : Y l = (step^[i] x : ℂ)) (yr : Y r = (step^[j] x : ℂ))
    (hc : ratHeight (along x (-z) i) ≤ h) (hd : ratHeight (along x (-z) j) ≤ h) :
    Bad C.d C.M C.P P h Y := by
  obtain ⟨T,adm,ev⟩ := f.four_terms (P:=P) four hc hd l r i (ones (word i x)) j (ones (word j x))
  refine ⟨T,adm,?_,?_⟩
  · rw [ev,yl,yr,along,along]
    push_cast
    ring
  · refine ⟨fun a => if a=l then 1 + (along x (-z) i : ℂ) else (along x (-z) j : ℂ),?_⟩
    rw [ev,ite_eq_left rfl,ite_eq_right ne.symm,add_sub_cancel_right,sub_self,mul_zero,sub_zero,mul_one]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))

/-- For any auxiliary list B, at most its cardinality many coordinates
can be blocked. The actual test parameters P may even be empty. -/
theorem exactCount_few (k : ℕ) {C : Format} (f : FullFormat C) (four : 4 ≤ C.M)
    (x N : ℕ) (a b β : ℝ) (B P : Finset ℂ) :
    ∀ v ∈ tuples k (levels a b), Exact C P x N β v →
      (Finset.univ.filter (fun i => v i ∈ blocked x N a b β B)).card ≤ B.card := by
  intro v _hv ex
  let A := Finset.univ.filter (fun i => v i ∈ blocked x N a b β B)
  have witnesses : ∀ i ∈ A, ∃ z : ℚ, (z:ℂ) ∈ B ∧
      ratHeight (along x (-z) (hits x N (v i))) ≤ β*N := fun _ hi =>
    (mem_filter.mp (mem_filter.mp hi).2).2
  choose! z hz hc using witnesses
  refine Finset.card_le_card_of_injOn (fun i => (z i : ℂ)) (fun i hi => hz i hi) ?_
  intro l hl r hr e
  have eq : z l = z r := Rat.cast_injective e
  by_contra ne
  have hd := hc r hr
  rw [← eq] at hd
  exact ex.2.2 (f.bad_collision four _ ne rfl rfl (hc l hl) hd)

end Crossings.Finite
