module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith

/-! Central Hankel rank on a finite word, over any field.
Indices refer to a width d, so a row has d+1 coefficients. -/

@[expose] public section
namespace CollatzRank

open Matrix Module

variable {K : Type*} [Field K]

def hankel (a : ℕ → K) (m n : ℕ) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => a (i.val + j.val)

noncomputable def wordRank (a : ℕ → K) (N d : ℕ) : ℕ :=
  (hankel a (N-d) (d+1)).rank

noncomputable def centralRank (a : ℕ → K) (N : ℕ) : ℕ :=
  wordRank a N ((N-1)/2)

noncomputable def relations (a : ℕ → K) (N d : ℕ) :=
  LinearMap.ker (hankel a (N-d) (d+1)).mulVecLin

theorem mem_relations {a : ℕ → K} {N d : ℕ} {v : Fin (d+1) → K} :
    v ∈ relations a N d ↔ ∀ t < N-d, ∑ i, a (t+i.val) * v i = 0 := by
  simp only [relations, LinearMap.mem_ker, funext_iff, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, hankel, Matrix.of_apply, Pi.zero_apply]
  exact ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t t.isLt⟩

theorem wordRank_add_nullity (a : ℕ → K) (N d : ℕ) :
    wordRank a N d + finrank K (relations a N d) = d+1 := by
  unfold wordRank Matrix.rank relations
  rw [LinearMap.finrank_range_add_finrank_ker, finrank_pi, Fintype.card_fin]

theorem wordRank_symm (a : ℕ → K) {N d : ℕ} (h : d < N) :
    wordRank a N (N-1-d) = wordRank a N d := by
  unfold wordRank
  rw [show N-(N-1-d) = d+1 by omega, show N-1-d+1 = N-d by omega]
  have ht : hankel a (d+1) (N-d) = (hankel a (N-d) (d+1))ᵀ := by
    ext i j
    exact congrArg a (Nat.add_comm i.val j.val)
  rw [ht, Matrix.rank_transpose]

/-- Append a zero at the low-degree end. -/
def shiftCoeffs (K : Type*) [Field K] (d : ℕ) :
    (Fin d → K) →ₗ[K] (Fin (d+1) → K) where
  toFun v := Fin.cons 0 v
  map_add' v w := by ext i; cases i using Fin.cases <;> simp
  map_smul' c v := by ext i; cases i using Fin.cases <;> simp

@[simp] theorem shiftCoeffs_zero {d : ℕ} (v : Fin d → K) :
    shiftCoeffs K d v 0 = 0 := rfl

@[simp] theorem shiftCoeffs_succ {d : ℕ} (v : Fin d → K) (i : Fin d) :
    shiftCoeffs K d v i.succ = v i := by simp [shiftCoeffs]

theorem shiftCoeffs_injective (K : Type*) [Field K] (d : ℕ) :
    Function.Injective (shiftCoeffs K d) := by
  intro v w h
  funext i
  simpa using congrFun h i.succ

theorem shift_relations (a : ℕ → K) (N d : ℕ) :
    (relations a N d).map (shiftCoeffs K (d+1)) ≤ relations a N (d+1) := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
  rw [mem_relations] at hv ⊢
  intro t ht
  rw [Fin.sum_univ_succ]
  simp only [shiftCoeffs_zero, shiftCoeffs_succ, Fin.val_succ, mul_zero, zero_add]
  simpa only [Nat.add_assoc, Nat.add_comm 1] using hv (t+1) (by omega)

theorem pad_relations {a : ℕ → K} {N d : ℕ} {v : Fin (d+1) → K}
    (hv : v ∈ relations a N d) :
    (Fin.snoc v 0 : Fin (d+2) → K) ∈ relations a N (d+1) := by
  rw [mem_relations] at hv ⊢
  intro t ht
  rw [Fin.sum_univ_castSucc]
  simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, mul_zero, add_zero] using
    hv t (by omega)

/-- The shift inclusion is strict as soon as one nonzero relation exists.
The row labels may be changed when the width increases. -/
theorem shift_pad_lt {d : ℕ}
    {U : Submodule K (Fin (d+1) → K)} {V : Submodule K (Fin (d+2) → K)}
    (hne : U ≠ ⊥) (hs : U.map (shiftCoeffs K (d+1)) ≤ V)
    (hp : ∀ v ∈ U, (Fin.snoc v 0 : Fin (d+2) → K) ∈ V) :
    U.map (shiftCoeffs K (d+1)) < V := by
  refine lt_of_le_of_ne hs ?_
  intro he
  have descend (v : Fin (d+1) → K) (hv : v ∈ U) :
      ∃ w ∈ U, shiftCoeffs K (d+1) w = (Fin.snoc v 0 : Fin (d+2) → K) := by
    apply Submodule.mem_map.mp
    rw [he]
    exact hp v hv
  have hz (i : ℕ) (hi : i < d+1) : ∀ v ∈ U, v ⟨i,hi⟩ = 0 := by
    induction i with
    | zero =>
      intro v hv
      obtain ⟨w, _, hw⟩ := descend v hv
      have h := congrFun hw (Fin.castSucc (0 : Fin (d+1)))
      rw [Fin.snoc_castSucc, Fin.castSucc_zero, shiftCoeffs_zero] at h
      exact h.symm
    | succ i ih =>
      intro v hv
      obtain ⟨w, hw, h⟩ := descend v hv
      let j : Fin (d+1) := ⟨i, by omega⟩
      have hh := congrFun h (Fin.castSucc ⟨i+1,hi⟩)
      rw [Fin.snoc_castSucc, show Fin.castSucc (⟨i+1,hi⟩ : Fin (d+1)) = j.succ by rfl,
        shiftCoeffs_succ] at hh
      exact hh.symm.trans (ih j.isLt w hw)
  apply hne
  refine eq_bot_iff.mpr ?_
  intro v hv
  change v = 0
  funext i
  exact hz i i.isLt v hv

theorem shift_relations_lt (a : ℕ → K) (N d : ℕ) (hne : relations a N d ≠ ⊥) :
    (relations a N d).map (shiftCoeffs K (d+1)) < relations a N (d+1) := by
  exact shift_pad_lt hne (shift_relations a N d) (fun _ => pad_relations)

theorem wordRank_step (a : ℕ → K) {N d : ℕ} (h : wordRank a N d < d+1) :
    wordRank a N (d+1) ≤ wordRank a N d := by
  have h₀ := wordRank_add_nullity a N d
  have h₁ := wordRank_add_nullity a N (d+1)
  have hne : relations a N d ≠ ⊥ := by
    intro he
    rw [he] at h₀
    simp at h₀
    omega
  have hs := Submodule.finrank_lt_finrank_of_lt (shift_relations_lt a N d hne)
  rw [← (Submodule.equivMapOfInjective _ (shiftCoeffs_injective K _) _).finrank_eq] at hs
  omega

theorem wordRank_antitone_after (a : ℕ → K) {N d e : ℕ}
    (h : wordRank a N d < d+1) (he : d ≤ e) : wordRank a N e ≤ wordRank a N d := by
  induction e, he using Nat.le_induction with
  | base => exact le_rfl
  | succ e he ih => exact (wordRank_step a (by omega : wordRank a N e < e+1)).trans ih

theorem wordRank_le_central (a : ℕ → K) {N d : ℕ} (hd : d < N) :
    wordRank a N d ≤ centralRank a N := by
  let c := (N-1)/2
  change wordRank a N d ≤ wordRank a N c
  have left (j : ℕ) (hj : j ≤ c) : wordRank a N j ≤ wordRank a N c := by
    by_contra! h
    have hjw : wordRank a N j ≤ j+1 := Matrix.rank_le_width _
    have h₀ : wordRank a N c < c+1 := by omega
    have h₁ : c ≤ N-1-j := by dsimp [c] at *; omega
    have h₂ := wordRank_antitone_after a h₀ h₁
    rw [wordRank_symm a (by dsimp [c] at hj; omega : j < N)] at h₂
    exact (not_le_of_gt h) h₂
  by_cases hl : d ≤ c
  · exact left d hl
  · rw [← wordRank_symm a hd]
    exact left _ (by dsimp [c] at *; omega)

theorem wordRank_profile (a : ℕ → K) {N d : ℕ} (hd : d < N) :
    wordRank a N d = min (min (d+1) (N-d)) (centralRank a N) := by
  have left (j : ℕ) (hj : j ≤ (N-1)/2) :
      wordRank a N j = min (j+1) (centralRank a N) := by
    have h₀ : wordRank a N j ≤ j+1 := Matrix.rank_le_width _
    have h₁ := wordRank_le_central a (by omega : j < N)
    by_cases h : wordRank a N j < j+1
    · have h₂ : centralRank a N ≤ wordRank a N j := wordRank_antitone_after a h hj
      omega
    · omega
  by_cases h : d ≤ (N-1)/2
  · rw [left d h, min_eq_left (by omega : d+1 ≤ N-d)]
  · rw [← wordRank_symm a hd, left _ (by omega), show N-1-d+1 = N-d by omega,
      min_eq_right (by omega : N-d ≤ d+1)]

end CollatzRank
