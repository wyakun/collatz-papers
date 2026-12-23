module

public import Collatz.Bridge.Assembly

/-!
# Uniform bounded bridges for a moving lattice
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Filter Rates
open scoped Topology

variable {D : Line} {A ε : ℝ}

lemma U_lower (hD : D.Regular) {x : ℝ} (hx : 0 < x) : 1 ≤ D.U x := by
  have h₀ : bag 0 = {[]} := by ext w; simp
  have hu : D.Up [] := by
    intro u v h hn
    simp at h
    exact (hn h.1).elim
  have hm : D.Q D.q 0 0 = 1 := by
    simp [Q,law,sum_filter,h₀,hu,weight]
  have he : D.part x 0 = 1 := by simp [part,strip,levels,sum_filter,h₀,hm,hx]
  apply le_trans _ (partial_le hD 1 x)
  simp [partialU,he]

theorem renewal_bounds (hD : D.Regular) :
    ∃ C : ℝ, ∀ x : ℝ, 0 < x → 1 ≤ D.U x ∧ D.U x ≤ C * (1+x)^2 := by
  refine ⟨(72 / varBit D.q ^ 3) * ∑' j, decay j,?_⟩
  intro x hx
  refine ⟨U_lower hD hx,(U_bound hD hx.le le_rfl).trans ?_⟩
  have ht : 0 ≤ ∑' j, decay j := tsum_nonneg fun j => (decay_pos j).le
  have hv := varBit_pos hD.1
  have hh : (↑(⌊x⌋₊+1:ℕ):ℝ) ≤ 1+x := by
    rw [Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add le_rfl (Nat.floor_le hx.le)
  rw [stripCost,ballotCost]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 72*(x+1)/varBit D.q^3)) ht)
  exact le_of_eq (by ring)

lemma bridge_seq {I : Type*} {F : Filter I} {n : I → ℕ} {a b : I → ℝ}
    (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (h₁ : ∀ i, a i ≤ A) (h₂ : ∀ i, b i ≤ A) (hc : ∀ i, D.Compatible (n i) (b i-a i)) :
    Tendsto (fun i => Real.sqrt (n i)^3 * D.kernel D.q (n i) (a i) (b i) -
      density D.q * D.flip.U (a i) * D.U (b i)) F (𝓝 0) := by
  apply replace_scale (C := density D.q * totalCost D.q A * totalCost D.q A)
    hn (bridge_rt hD ha hn h₁ h₂ hc)
  intro i
  rw [abs_mul,abs_of_nonneg (U_nonneg hD _)]
  exact mul_le_mul (U_control hD.flip ha (h₁ i)) (U_bound hD ha (h₂ i))
    (U_nonneg hD _) (mul_nonneg (density_pos hD.1).le (total_nonneg hD.1 ha))

/-- The allowed argument may approach the endpoint of any half-open
interval in the renewal sum. No uniform distance is assumed. -/
theorem bounded_bridge (hD : D.Regular) (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ, a ≤ A → b ≤ A → D.Compatible n (b-a) →
      |Real.sqrt n^3 * D.kernel D.q n a b - density D.q * D.flip.U a * D.U b| < ε := by
  let P (n : ℕ) (y : ℝ × ℝ) := y.1 ≤ A ∧ y.2 ≤ A ∧ D.Compatible n (y.2-y.1)
  let f (n : ℕ) (y : ℝ × ℝ) := Real.sqrt n^3 * D.kernel D.q n y.1 y.2 -
    density D.q * D.flip.U y.1 * D.U y.2
  have ht : ∀ᶠ n in atTop, ∀ y, P n y → |f n y| < ε := by
    apply uniformize _ _ _ he
    intro n x hn hu
    exact bridge_seq hD ha hn (fun i => (hu i).1) (fun i => (hu i).2.1)
      (fun i => (hu i).2.2)
  filter_upwards [ht] with n h a b h₁ h₂ hc
  exact h (a,b) ⟨h₁,h₂,hc⟩

theorem slope_bridge (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ, 0 < a → a ≤ A → 0 < b → b ≤ A →
      (∃ m : ℤ, b-a = (m:ℝ) - n*slope) →
      |Real.sqrt n^3 * standard.kernel slope n a b -
        density slope * standard.flip.U a * standard.U b| < ε := by
  filter_upwards [bounded_bridge regular_standard ha he] with n h a b _ h₁ _ h₂ hc
  obtain ⟨m,hm⟩ := hc
  exact h a b h₁ h₂ ⟨m,by simpa [standard] using hm⟩

end Collatz.Bridge.Line
