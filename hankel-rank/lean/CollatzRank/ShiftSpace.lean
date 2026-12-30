module

public import CollatzRank.SequenceFilter
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Dimension and initial-value lemmas for forward-invariant spaces. -/

@[expose] public section
namespace CollatzRank
open Polynomial Submodule
noncomputable section

variable {K : Type*} [Field K]

def tailAt (u : ℕ → K) (j : ℕ) : ℕ → K := fun i => u (i+j)

def ClosedShift (V : Submodule K (ℕ → K)) : Prop :=
  ∀ ⦃u⦄, u ∈ V → forward K u ∈ V

theorem ClosedShift.tail {V : Submodule K (ℕ → K)} (hV : ClosedShift V)
    {u : ℕ → K} (hu : u ∈ V) (j : ℕ) : tailAt u j ∈ V := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    have h : tailAt u (j+1) = forward K (tailAt u j) := by
      funext t
      change u (t+(j+1)) = u (t+1+j)
      rw [show t+(j+1) = t+1+j by omega]
    rw [h]
    exact hV ih

theorem closedShift_range {ι : Type*} (v : ι → ℕ → K)
    (h : ∀ i, forward K (v i) ∈ span K (Set.range v)) :
    ClosedShift (span K (Set.range v)) := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a y _ hy => rw [map_smul]; exact smul_mem _ a hy

theorem ClosedShift.zero_of_initial {ι : Type*} [Fintype ι] {v : ι → ℕ → K}
    (hV : ClosedShift (span K (Set.range v)))
    {u : ℕ → K} (hu : u ∈ span K (Set.range v))
    (h0 : ∀ i < Fintype.card ι, u i = 0) : u = 0 := by
  classical
  let V := span K (Set.range v)
  let _ : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range v)
  let n := Fintype.card ι
  let f : Fin (n+1) → V := fun j => ⟨tailAt u j.val, hV.tail hu j.val⟩
  have hd : ¬LinearIndependent K f := by
    intro h
    have h₁ := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at h₁
    have h₂ : Module.finrank K V ≤ n := finrank_range_le_card (R := K) v
    exact Nat.not_succ_le_self n (h₁.trans h₂)
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  have hn : ofFn (n+1) c ≠ 0 := by
    intro h
    have h' := injective_ofFn _ (h.trans (ofFn_zero _).symm)
    exact hi (congrFun h' i)
  apply act_unique hn
  · have he := congrArg V.subtype hc
    rw [map_sum, map_zero] at he
    funext t
    rw [act_ofFn]
    simpa only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      f, Submodule.subtype_apply, tailAt] using congrFun he t
  · intro t ht
    exact h0 t (lt_of_lt_of_le ht (Nat.le_of_lt_succ
      (ofFn_natDegree_lt (Nat.succ_pos _) c)))

def firstTails (u : ℕ → K) (k : ℕ) : Fin k → ℕ → K :=
  fun j => tailAt u j.val

theorem shift_span {p : K[X]} (hp : p ≠ 0) {u : ℕ → K} (h : act p u = 0) :
    u ∈ span K (Set.range (firstTails u p.natDegree)) ∧
    ClosedShift (span K (Set.range (firstTails u p.natDegree))) := by
  let V := span K (Set.range (firstTails u p.natDegree))
  have htail (j : ℕ) (hj : j ≤ p.natDegree) : tailAt u j ∈ V := by
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact subset_span (Set.mem_range_self (f := firstTails u p.natDegree) ⟨j,hj⟩)
    · have he : tailAt u p.natDegree =
          ∑ i : Fin p.natDegree, (recPoly p).coeffs i • firstTails u p.natDegree i := by
        funext t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, firstTails, tailAt]
        exact (act_eq_zero hp _).mp h t
      rw [he]
      exact V.sum_mem fun i _ => V.smul_mem _ (subset_span (Set.mem_range_self i))
  refine ⟨htail 0 (Nat.zero_le _),closedShift_range _ ?_⟩
  intro j
  have he : forward K (firstTails u p.natDegree j) = tailAt u (j.val+1) := by
    funext t
    change u (t+1+j.val) = u (t+(j.val+1))
    rw [show t+1+j.val = t+(j.val+1) by omega]
  rw [he]
  exact htail _ j.isLt

end
end CollatzRank
