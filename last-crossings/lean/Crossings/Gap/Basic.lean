module
public import Crossings.Gap.Data
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function Submodule

variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

/-- The set of bounded products before adjoining coefficients in K. -/
def products : Set L := {x : L | ∃ g ∈ D.G, (g : L) = x}

theorem unit_mem {g : Lˣ} (hg : g ∈ D.G) : (g : L) ∈ D.B := by
  rw [D.generate]
  exact IntermediateField.subset_adjoin K _ ⟨g,hg,rfl⟩

@[simp] theorem w_one (v : V) : D.w v 1 = 0 := by simpa using D.w_const v 1

theorem w_neg (v : V) (x : L) : D.w v (-x) = D.w v x := by
  by_cases h : x = 0
  · simp [h]
  have hm : D.w v (-1) = 0 := by simpa using D.w_const v (-1)
  simpa [hm] using D.w_mul v (-1) x (neg_ne_zero.mpr one_ne_zero) h

theorem w_inv (v : V) (x : L) : D.w v x⁻¹ = - D.w v x := by
  by_cases h : x = 0
  · simp [h,D.w_zero]
  have m := D.w_mul v x x⁻¹ h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h,D.w_one] at m
  linarith

theorem w_div (v : V) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    D.w v (x/y) = D.w v x - D.w v y := by
  rw [div_eq_mul_inv, D.w_mul v _ _ hx (inv_ne_zero hy), D.w_inv, sub_eq_add_neg]

theorem w_pow (v : V) (x : L) (n : ℕ) : D.w v (x^n) = (n:ℝ) * D.w v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx,D.w_zero]
    rw [pow_succ,D.w_mul v _ _ (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem w_zpow (v : V) (x : L) (n : ℤ) : D.w v (x^n) = (n:ℝ) * D.w v x := by
  rcases n with (n|n)
  · simpa using D.w_pow v x n
  · simp only [zpow_negSucc, D.w_inv, D.w_pow, Int.cast_negSucc, Nat.cast_succ, neg_mul]

theorem w_smul (v : V) {a : K} (ha : a ≠ 0) (x : L) : D.w v (a • x) = D.w v x := by
  by_cases h : x = 0
  · simp [h]
  rw [Algebra.smul_def,D.w_mul v _ _ ((map_ne_zero _).mpr ha) h,D.w_const,zero_add]

theorem w_prod (v : V) {I : Type} (s : Finset I) (x : I → L)
    (h : ∀ i ∈ s, x i ≠ 0) : D.w v (∏ i ∈ s, x i) = ∑ i ∈ s, D.w v (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have nz := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,D.w_mul v _ _
      (h _ (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.mpr nz),ih nz]

theorem w_sum (v : V) {I : Type} (s : Finset I) (x : I → L)
    {r : ℝ} (h : ∀ i ∈ s, x i ≠ 0 → r ≤ D.w v (x i))
    (ne : ∑ i ∈ s, x i ≠ 0) : r ≤ D.w v (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ne
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at ne ⊢
    specialize ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    specialize h i (Finset.mem_insert_self ..)
    by_cases hz : x i = 0
    · rw [hz,zero_add] at ne ⊢
      exact ih ne
    by_cases hs : ∑ j ∈ s, x j = 0
    · rw [hs, add_zero]
      exact h hz
    exact (le_min (h hz) (ih hs)).trans (D.w_add _ _ _ hz hs ne)

theorem total_unit {g : Lˣ} (hg : g ∈ D.G) : ∑' v, D.w v (g : L) = 0 := by
  have h := D.units _ (D.G.inv_mem hg)
  rw [Units.val_inv_eq_inv_val, ← D.e_eq_zero, D.e_inv _ (D.units _ hg),neg_eq_zero] at h
  exact h

theorem quotient_small {g u : Lˣ} (hg : g ∈ D.G) (hu : u ∈ D.G)
    (same : ∀ v, D.w v (g:L) = D.w v (u:L)) :
    ∃ a : K, (g : L) = a • (u : L) := by
  have h := D.units _ (D.G.div_mem hg hu)
  rw [Units.val_div_eq_div_val] at h
  obtain ⟨a,ha⟩ := D.small _ h fun v => by rw [D.w_div v g.ne_zero u.ne_zero,same,sub_self]
  exact ⟨a,by rw [Algebra.smul_def,ha,div_mul_cancel₀ _ u.ne_zero]⟩


end Data
end Crossings.Gap

