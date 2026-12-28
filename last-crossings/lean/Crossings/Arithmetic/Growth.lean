module
public import Crossings.Arithmetic.Completion
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Polynomial growth and rational bases for moving coefficients. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External Set Submodule Module


open scoped Topology

/-- A polynomially bounded positive dimension sequence cannot support
a strict exponential gain at every step. -/
theorem growth_barrier (f : ℕ → ℕ) (k : ℕ) (hp : ∀ t, 0 < f t)
    (hu : ∀ t, f t ≤ (t+1)^k) {a b : ℝ}
    (h : ∀ t, f t * a ≤ f (t+1) * b) : a ≤ b := by
  by_contra! ne
  have h0 : f 0 = 1 := le_antisymm (by simpa using hu 0) (hp 0)
  have hb : 0 < b := by
    by_contra! e
    have g := h 0
    rw [h0,Nat.cast_one,one_mul] at g
    have hf : (1:ℝ) ≤ f (0+1) := by exact_mod_cast hp (0+1)
    linarith [mul_le_mul_of_nonpos_right hf e]
  let r := a / b
  have hr : 1 < r := (one_lt_div hb).mpr ne
  have rp : 0 < r := zero_lt_one.trans hr
  have lower (t : ℕ) : r ^ t ≤ f t := by
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      rw [pow_succ]
      apply (mul_le_mul_of_nonneg_right ih rp.le).trans
      rw [show r = a / b from rfl,← mul_div_assoc]
      exact (div_le_iff₀ hb).mpr (h t)
  have lt := (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
    (gt_mem_nhds (one_div_pos.mpr rp))
  obtain ⟨n,hn,ng⟩ := (lt.and (eventually_ge_atTop 1)).exists
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ng)
  change ((t.succ:ℕ):ℝ)^k / r^t.succ < 1/r at hn
  rw [pow_succ,←div_div] at hn
  have u : ((t.succ:ℕ):ℝ)^k < r^t := (div_lt_one (pow_pos rp t)).mp
    ((div_lt_div_iff_of_pos_right rp).mp hn)
  exact u.not_ge ((lower t).trans (by exact_mod_cast hu t))

namespace Box
variable {σ K : Type*} [Field K] [CharZero K] [Fintype σ] (c : σ → K)

def mon (t : ℕ) (a : σ → Fin (t+1)) : K := ∏ i, c i ^ (a i).val

def M (t : ℕ) := span ℚ (range (mon c t))

instance (t : ℕ) : Module.Finite ℚ (M c t) :=
  Module.Finite.span_of_finite ℚ (finite_range _)

def size (t : ℕ) : ℕ := finrank ℚ (M c t)

theorem one (t : ℕ) : (1:K) ∈ M c t := by
  apply subset_span
  exact ⟨fun _ => 0,by simp [mon]⟩

theorem pos (t : ℕ) : 0 < size c t := by
  let _ : Nontrivial (M c t) := ⟨⟨⟨1,one c t⟩,0,fun e =>
    one_ne_zero (congrArg Subtype.val e)⟩⟩
  exact Module.finrank_pos

theorem bound (t : ℕ) : size c t ≤ (t+1) ^ Fintype.card σ := by
  classical
  have h := finrank_range_le_card (R := ℚ) (mon c t)
  simpa [Fintype.card_fun] using! h

theorem multiply (t : ℕ) (i : σ) {x : K} (hx : x ∈ M c t) : c i * x ∈ M c (t+1) := by
  classical
  have h : M c t ≤ (M c (t+1)).comap (LinearMap.mul ℚ K (c i)) := by
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    let b := fun j => if j = i then (a j).succ else (a j).castSucc
    show c i * mon c t a ∈ M c (t+1)
    apply subset_span
    refine ⟨b,?_⟩
    have e (j) : c j ^ (b j).val = (if j = i then c i else 1) * c j ^ (a j).val := by
      by_cases g : j = i
      · subst j
        simp [b,pow_succ']
      · simp [b,g]
    unfold mon
    simp only [e,Finset.prod_mul_distrib]
    simp
  exact h hx

def g (t : ℕ) (i : Fin (size c t)) : K := (Module.finBasis ℚ (M c t) i).val

theorem free (t : ℕ) : LinearIndependent ℚ (g c t) :=
  (Module.finBasis ℚ (M c t)).linearIndependent.map' (M c t).subtype (ker_subtype _)

theorem mem (t : ℕ) (i : Fin (size c t)) : g c t i ∈ M c t :=
  (Module.finBasis ℚ (M c t) i).property

theorem gen (t : ℕ) : span ℚ (range (g c t)) = M c t := by
  let e := Module.finBasis ℚ (M c t)
  change span ℚ (range ((M c t).subtype ∘ e)) = _
  rw [Set.range_comp,←map_span,e.span_eq,Submodule.map_top,range_subtype]

end Box

end Crossings.Arithmetic
