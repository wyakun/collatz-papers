module
public import Crossings.Sharp.PairSparse
public import Crossings.Sharp.StateLift

/-! Inverse-prefix exclusion in the three-term example. Algebraic
independence is required only for the common intercept and the slopes,
over the small-height field of the original scale. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Filter Arithmetic Parameters Crossings.Finite
open scoped Classical

variable {U : Ultrafilter ℕ}

/-- For a vanishing normalized height bound and any fixed degree, the
inverse prefixes of the periodic tail eventually pass every parameter-free
test with at most three terms. The input coefficients rᵢ may be arbitrary
nonzero elements of K. -/
theorem pair_pass (s : Scale U) {d M k : ℕ} (hM : M ≤ 3)
    {h : ℕ → ℝ} (hh : s.Rate h 0) {Y : ℕ → (Fin k ⊕ Fin k) → ℂ}
    (C : s.L) (X : Fin k → s.L) (r : Fin k → s.K) (hr : ∀ i, r i ≠ 0)
    (ai : AlgebraicIndependent s.K (fun i : Option (Fin k) => i.elim C X))
    (hy : ∀ i, up U (fun n => Y n i) =
      inc U (Sum.elim (fun j => C + (r j).val * X j) X i).val) :
    ∀ᶠ n in (U : Filter ℕ), ¬ Bad d M ∅ ∅ (h n) (Y n) := by
  by_contra bad
  obtain ⟨c,z,v,Z,pure,ev,nz⟩ := bad_lift s hh
    ((not_eventually.mp bad).eventually.mono fun _ hn => not_not.mp hn)
  let f : s.L →+* A U := (inc U).comp s.L.subtype
  let F := s.K.map f
  let lift (a : s.K) : F := ⟨f a.val, a.val, a.property, rfl⟩
  let y : Option (Fin k) → s.L := fun i => i.elim C X
  have ai' : AlgebraicIndependent F (f ∘ y) := (ai_map f).mpr ai
  have hr' (i) : (lift ∘ r) i ≠ 0 := by
    intro eq
    apply hr i
    apply Subtype.ext
    apply f.injective
    change f (r i).val = f 0
    rw [map_zero]
    exact congrArg Subtype.val eq
  have obs : (fun t => up U (fun n => Y n t)) = Pair.forms (lift ∘ r) (f ∘ y) := by
    funext t
    rw [hy]
    rcases t with j | j
    · change f (C + (r j).val * X j) = f C + f (r j).val * f (X j)
      rw [map_add, map_mul]
    · rfl
  have trivial (i) : z i = 1 := pure_empty (pure i)
  simp only [trivial, mul_one, obs] at ev nz
  exact nz (Pair.three_terms hr' ai' hM (lift ∘ c) v ev Z)

end Crossings.Sharp
