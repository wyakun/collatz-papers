module
public import Crossings.Orbit.Shadow
public import Crossings.Orbit.Charge
public import Crossings.Geometry.Events

/-! Valuations and support on a single class of last crossings. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

/-- Part of the integral monomial expansion used at the cuts. -/
structure Expansion where
  term : (Place → ℝ) → W.scale.L
  coeff : W.scale.L → (Place → ℝ) →₀ W.scale.K
  sub : ∀ {u z}, u ∈ W.scale.B → u ∈ W.scale.O → z ∈ W.scale.B → z ∈ W.scale.O →
    coeff (u-z) = coeff u - coeff z
  repr : ∀ {z}, z ∈ W.scale.B → z ∈ W.scale.O →
    (coeff z).sum (fun v a => a • term v) = z
  integral : ∀ {z v}, coeff z v ≠ 0 → term v ∈ W.scale.O
  nz : ∀ {z v}, coeff z v ≠ 0 → term v ≠ 0
  weight : ∀ {z v}, coeff z v ≠ 0 → ∀ p, W.scale.w p (term v) = v p
  cut : ∀ {z v}, coeff z v ≠ 0 → ∀ p, W.scale.w p z ≤ v p

/-- Index of the global slope at the last crossing of c. -/
def slopeTag (c : ℝ) : Place → ℝ := fun p => W.scale.w p (W.X (W.I c))

namespace Expansion
variable {W : Window U H J x} (F : W.Expansion)
variable {z : W.scale.L} {v : Place → ℝ} {c d : ℝ}

theorem zero : F.coeff 0 = 0 := by
  have h := F.sub W.scale.B.zero_mem W.scale.O.zero_mem W.scale.B.zero_mem W.scale.O.zero_mem
  simpa only [sub_self] using h

theorem source_nonzero (h : F.coeff z v ≠ 0) : z ≠ 0 := by
  intro e
  rw [e,F.zero] at h
  exact h rfl

/-- If a term dominates the slope at all places, the quotient is a
constant. This is precisely the equality case of the product formula. -/
theorem compare (h : F.coeff z v ≠ 0) (le : ∀ p, W.slopeTag c p ≤ v p) :
    v = W.slopeTag c ∧ ∃ a : W.scale.K, F.term v = W.X (W.I c) * a.val := by
  have k : F.term v / W.X (W.I c) ∈ W.scale.K := by
    apply W.scale.zero_rates
    · rw [div_eq_mul_inv]
      exact W.scale.O.mul_mem (F.integral h) (W.X_unit _).inv.mem
    · intro p
      rw [W.scale.w_div _ (F.nz h) (W.X_ne _),F.weight h]
      exact sub_nonneg.mpr (le p)
  constructor
  · ext p
    have w := W.scale.w_small p k
    rw [W.scale.w_div _ (F.nz h) (W.X_ne _),F.weight h] at w
    exact sub_eq_zero.mp w
  · exact ⟨⟨_,k⟩,(mul_div_cancel₀ _ (W.X_ne _)).symm⟩

theorem between (hc : c ∈ W.band) (p : c ≤ d)
    (h : F.coeff (W.S (W.I d) - W.S (W.I c)) v ≠ 0) :
    (-W.slopeTag c v3 < -v v3 ∨ v = W.slopeTag c) ∧ -v v3 ≤ -W.slopeTag d v3 := by
  have ne := F.source_nonzero h
  refine ⟨?_,neg_le_neg ((W.diff_right p ne).trans (F.cut h _))⟩
  by_cases lt : v v3 < W.slopeTag c v3
  · exact Or.inl (neg_lt_neg lt)
  right
  apply (F.compare h ?_).1
  intro w
  by_cases e : w = v3
  · rw [e]
    exact le_of_not_gt lt
  exact (W.diff_left hc p ne w e).trans (F.cut h w)

theorem two_slopes (hb : z ∈ W.scale.B) (ho : z ∈ W.scale.O)
    (sub : ∀ i, F.coeff z i ≠ 0 → i = W.slopeTag c ∨ i = W.slopeTag d) :
    ∃ a b : W.scale.K, z = W.X (W.I c) * a.val + W.X (W.I d) * b.val := by
  rw [← F.repr hb ho,Finsupp.sum]
  refine Finset.sum_induction _
    (fun r => ∃ a b : W.scale.K, r = W.X (W.I c) * a.val + W.X (W.I d) * b.val)
    ?_ ⟨0,0,by simp⟩ ?_
  · rintro r s ⟨a,b,rfl⟩ ⟨u,w,rfl⟩
    refine ⟨a+u,b+w,?_⟩
    simp only [Subfield.coe_add]
    ring
  · intro i hi
    have nz := Finsupp.mem_support_iff.mp hi
    rcases sub i nz with e|e
    · obtain ⟨a,ha⟩ := (F.compare (c := c) nz (fun p => (congrFun e p).ge)).2
      refine ⟨F.coeff z i * a,0,?_⟩
      rw [ha,Algebra.smul_def]
      change (F.coeff z i).val * _ = W.X (W.I c) * ((F.coeff z i).val * a.val) + _ * 0
      ring
    · obtain ⟨a,ha⟩ := (F.compare (c := d) nz (fun p => (congrFun e p).ge)).2
      refine ⟨0,F.coeff z i * a,?_⟩
      rw [ha,Algebra.smul_def]
      change (F.coeff z i).val * _ = _ * 0 + W.X (W.I d) * ((F.coeff z i).val * a.val)
      ring

theorem shadow (hb : W.S (W.I d) - W.S (W.I c) ∈ W.scale.B)
    (sub : ∀ i, F.coeff (W.S (W.I d) - W.S (W.I c)) i ≠ 0 →
      i = W.slopeTag c ∨ i = W.slopeTag d) : W.Shadow c d := by
  obtain ⟨a,b,h⟩ := F.two_slopes hb (W.scale.O.sub_mem (W.S_int _) (W.S_int _)) sub
  refine ⟨W.S (W.I c) + W.X (W.I c) * a.val,-a,b,?_,?_⟩
  · change _ = _ + W.X (W.I c) * (-a.val)
    ring
  · rw [add_assoc,← h]
    ring

end Expansion

end Crossings.Geometry.Window
