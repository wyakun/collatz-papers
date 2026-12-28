module
public import Crossings.Orbit.Light
public import Crossings.Gap.Expansion

/-! The monomial expansion and countability for the actual field B. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

/-- Use the fixed monomial representatives throughout a class. -/
def expansion (st : Schlickewei) : W.Expansion where
  term := (W.scale.data st).term
  coeff := (W.scale.data st).coeffs
  sub := (W.scale.data st).coeffs_sub
  repr := (W.scale.data st).sum_coeffs
  integral h := by
    obtain ⟨g,hg,e⟩ := (W.scale.data st).term_product h
    rw [← e]
    exact (W.scale.data st).units _ hg
  nz := (W.scale.data st).term_ne_zero
  weight := (W.scale.data st).w_term
  cut := (W.scale.data st).w_coeffs_le

theorem class_countable (st : Schlickewei) {T : Set ℝ} (h : W.BandClass T) :
    T.Countable :=
  h.count (W.expansion st)

theorem class_card (st : Schlickewei) {T : Set ℝ} (h : W.BandClass T) (l r : T) :
    (Icc l r).Finite ∧ (Icc l r).ncard ≤
      2 * (((W.scale.data st).coeffs (W.S (W.I r) - W.S (W.I l))).support.card + 1) :=
  h.card_between (W.expansion st) l r

theorem light (st : Schlickewei) : W.Light W.Shadow W.BClass :=
  W.light_of_expansion (W.expansion st)

end Crossings.Geometry.Window
