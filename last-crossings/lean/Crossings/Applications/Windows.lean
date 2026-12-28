module

public import Crossings.Applications.FiniteResults

/-! Entry points with no chosen limit profile. The input to the affine
test consists of two rational sequences and the actual intervening
word. The scale, durations and starting values precede the choice of
parameters in every conclusion. -/
@[expose] public section
noncomputable section
namespace Crossings
open Filter Set MeasureTheory External Arithmetic Parameters Geometry
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}

namespace Geometry.Window
variable (W : Window U H J x)

theorem removed_rational : W.removed W.RationalHit = W.removed W.Shadow := by
  ext h
  constructor
  · rintro ⟨c,d,hc,hd,v,w⟩
    exact ⟨c,d,hc,hd,v,(W.shadow_word (v.1.trans v.2).le).mpr w⟩
  · rintro ⟨c,d,hc,hd,v,w⟩
    exact ⟨c,d,hc,hd,v,(W.shadow_word (v.1.trans v.2).le).mp w⟩

theorem survivors_rational : W.G W.RationalHit = W.G W.Shadow := by
  rw [G,G,W.removed_rational]

theorem rational_link : W.Link W.RationalHit W.BClass := by
  rw [Link,W.removed_rational]
  exact W.link

/-- The quantitative part of Theorem 4.1 uses no splitting theorem. -/
theorem measured_levels (st : Schlickewei) :
    (∀ a b, W.h₀ ≤ a → a < b → b ≤ W.θ →
      b/gamma-a + Real.log 2 * W.cap W.RationalHit a b ≤
        volume.real (W.G W.RationalHit ∩ Ioo a b)) ∧
    (∀ a, W.h₀ ≤ a → ∀ᵐ b ∂volume.restrict (Ioo a W.θ),
      b/gamma-a < volume.real (W.G W.RationalHit ∩ Ioo a b)) ∧
    (W.h₀ = 0 → ∀ b, 0 < b → b ≤ W.θ →
      volume.real (W.G W.RationalHit ∩ Ioo 0 b) = b/gamma →
      volume.real (W.removed W.RationalHit ∩ Ioo 0 b) = (1-1/gamma)*b ∧
        ∀ c d, c ≤ d → Icc c d ⊆ W.removed W.RationalHit ∩ Ioo 0 b → W.e c d = 0) ∧
    (∀ a b, W.h₀ ≤ a → a < b → b ≤ W.θ →
      (volume.real (W.q '' Ioo a b) - a / Real.log 2)/gamma ≤
        volume.real (W.q '' (W.G W.RationalHit ∩ Ioo a b))) := by
  have cost := W.levelCost (W.budget st) W.rational_link
  exact ⟨fun _ _ l m r => by simpa only [sub_zero] using W.level_gain cost l m r,
    fun _ l => by simpa only [sub_zero] using W.strict_gain cost l,
    fun a _ h d e => W.equality_conditions cost a h d e,
    fun _ _ l m r => by simpa only [sub_zero] using W.range_gain cost l m r⟩

variable (st : Schlickewei)
  (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)
include st np

theorem rational_crossings (b : Set (A U)) (hb : b.Countable) :
    W.LastCrossings W.RationalHit (W.Both b) ∧
    W.LastCrossings W.RationalHit (W.EitherAtSome b) := by
  have light : W.Light W.RationalHit W.BClass := by
    rw [Light,W.survivors_rational]
    exact W.light st
  have dep (P : Event) (h : W.Dependent W.Shadow P) : W.Dependent W.RationalHit P := by
    rw [Dependent,W.removed_rational]
    exact h
  have e := W.last_crossings (W.budget st) W.rational_link (W.event_data st np hb)
    light (dep _ (W.event_dependent b))
  have both := e.project (fun _ _ => W.both) (dep _ (W.both_dependent b))
  exact ⟨both,both.project (fun _ _ => W.either_of_both) (dep _ (W.either_dependent b))⟩

/-- Theorem 4.1 from growth, positivity and two linear upper bounds.
One profile serves all countable sets of parameters. A void level band
is allowed, in which case the assertions on its points are vacuous. -/
theorem last_crossing_sequences
    (grow : Tendsto H (U : Filter ℕ) atTop) (pos : ∀ᶠ n in (U : Filter ℕ), 0 < x n)
    (duration : ∃ C : ℝ, ∀ᶠ n in (U : Filter ℕ), (J n:ℝ) ≤ C * H n)
    (initial : ∃ C : ℝ, ∀ᶠ n in (U : Filter ℕ), Real.log ((x n:ℝ)+1) ≤ C * H n) :
    ∃ V : Window U H J x, ∀ b : Set (A U), b.Countable →
      V.LastCrossings V.RationalHit (V.Both b) ∧
      V.LastCrossings V.RationalHit (V.EitherAtSome b) := by
  let s : Scale U := ⟨H,grow⟩
  obtain ⟨V⟩ := (exists_iff (J:=J) (x:=x) s).mpr ⟨pos,duration,initial⟩
  exact ⟨V,V.rational_crossings st np⟩

/-- Corollary 4.4 without a window parameter. -/
theorem independent_times
    (long : Tendsto J (U : Filter ℕ) atTop) (pos : ∀ᶠ n in (U : Filter ℕ), 0 < x n)
    {ε : ℝ} (he : 0 < ε)
    (ends : ∀ᶠ n in (U : Filter ℕ),
      bits (x n) ≤ (1-ε)*J n ∧ ε*J n ≤ bits (step^[J n] (x n))) :
    ∃ V : Window U (Finite.size J) J x, ∀ b : Set (A U), b.Countable →
      V.TimeCrossings V.BClass (V.Both b) ε := by
  have co : (U : Filter ℕ) ≤ atTop :=
    (show Scale U from ⟨Finite.size J, tendsto_natCast_atTop_atTop.comp long⟩).cofinal
  obtain ⟨V⟩ := Finite.window_exists co long pos (L:=1-ε) (ends.mono fun _ h => h.1)
  exact ⟨V,time_result st np V he ends⟩

end Geometry.Window

namespace Finite

/-- Theorem 6.1 in bit units with a single choice of the profile,
before any test data, and with the affine-word test of Section 4. -/
theorem optimal_windows (st : Schlickewei)
    (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)
    (long : Tendsto J (U : Filter ℕ) atTop) (pos : ∀ᶠ n in (U : Filter ℕ), 0 < x n)
    {L : ℝ} (init : ∀ᶠ n in (U : Filter ℕ), bits (x n) ≤ L * J n)
    {a b : ℕ → ℝ} {α δ : ℝ}
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (J n) (a n) (b n))
    (lo : Tendsto (fun n => a n / J n) (U : Filter ℕ) (𝓝 α))
    (hi : Tendsto (fun n => b n / J n) (U : Filter ℕ) (𝓝 δ)) (ad : α < δ) :
    ∃ V : Window U (size J) J x, ∀ (mode : Mode) (k : ℕ), 0 < k →
      ∀ C : Format, FullFormat C →
      (∀ s : ℕ, Tendsto (mode.F U k C x J a b s) (𝓝[>] 0)
        (𝓝 (mode.inner U k C x J a b s))) ∧
      Tendsto (mode.inner U k C x J a b) atTop
        (𝓝 ((volume.real (V.G V.RationalHit ∩ Ioo (α*Real.log 2) (δ*Real.log 2)) /
           Real.log 2)^k)) := by
  have co : (U : Filter ℕ) ≤ atTop :=
    (show Scale U from ⟨size J,tendsto_natCast_atTop_atTop.comp long⟩).cofinal
  obtain ⟨V⟩ := window_exists co long pos init
  have left : Ends U J a (α*Real.log 2) := by
    rw [ends_iff,mul_div_cancel_right₀ _ Geometry.log_two_pos.ne']
    exact lo
  have right : Ends U J b (δ*Real.log 2) := by
    rw [ends_iff,mul_div_cancel_right₀ _ Geometry.log_two_pos.ne']
    exact hi
  refine ⟨V,?_⟩
  intro mode k hk C f
  rw [V.survivors_rational]
  exact optimal_count st np V mode hk f band left right
    (mul_lt_mul_of_pos_right ad Geometry.log_two_pos)

end Finite
end Crossings
