module

public import Weights.Decay

/-! The infinite series at the first crossing, a common depth exponent, and the estimate with every initial depth included. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Bridge (decay decay_pos)

theorem realized_start {X n S : ℕ} {c : ℝ} (hn : 14 ≤ n)
    (ha : Starts.retained n c X) (hs : Starts.time n X = S) :
    ∀ i, 30 ≤ i → i ≤ S → pass (route (X%modulus) (bits X S) i) (flow 0 (bits X S) i) := by
  intro i hi hu
  obtain ⟨hm,he⟩ := bit_table hn ha hs hi hu
  rw [route_bits _ hu,flow_bits _ hu]
  refine ⟨Nat.mod_lt _ (by decide),?_,?_⟩
  · rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ modulus)]
  rw [table_period (show T^[i] X % modulus ≡ T^[i] X [MOD 3^depth] from Nat.mod_mod _ _)]
  exact he

theorem crossing_kernel (cert : Grid.Certificate) :
    ∃ (Ψ : ℕ → ℝ → ℝ) (C δ : ℝ), 0 < C ∧ 0 < δ ∧ δ < 1 ∧
      ∀ r h, pass r h →
        (1 ≤ Ψ r h ∧ h ≤ Ψ r h ∧ Ψ r h ≤ C*h) ∧
        Summable (stopped Ψ r h) ∧ (∑' j, stopped Ψ r h j) ≤ δ*Ψ r h ∧
        ∀ j, stopped Ψ r h j ≤ C*decay j*Ψ r h := by
  obtain ⟨f⟩ := barrier_exists cert
  obtain ⟨g⟩ := f.toKernel
  have hk := g.hK
  have hp := kernelCost_pos
  let C := max g.K (g.K*kernelCost)
  have hC : g.K ≤ C := le_max_left _ _
  refine ⟨g.F,C,g.δ,hk.trans_le hC,g.hδ.1,g.hδ.2,?_⟩
  intro r h ha
  have hf := fun r x (a : pass r x) => zero_le_one.trans (g.bounds r x a).1
  have hx := ha.pos
  have hh := g.bounds r h ha
  have hsum : ∀ n, ∑ j ∈ range n, stopped g.F r h j ≤ g.δ*g.F r h := by
    rintro (_|n)
    · simpa using mul_nonneg g.hδ.1.le (hf r h ha)
    · exact g.total r h ha n
  have hs := summable_of_sum_range_le (stopped_nn hf _ _) hsum
  refine ⟨⟨hh.1,hh.2.1,hh.2.2.trans (mul_le_mul_of_nonneg_right hC hx.le)⟩,hs,
    hs.tsum_le_of_sum_range_le hsum,?_⟩
  intro j
  apply (stopped_mono (fun r x a => (g.bounds r x a).2.2) r h j).trans
  apply (mul_le_mul_of_nonneg_left (stopped_flow_le ha.floor r j) hk.le).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (decay_pos _).le)
    hh.2.1 hx.le (mul_nonneg (hk.le.trans hC) (decay_pos _).le)

theorem terminal_laws (cert : Grid.Certificate) :
    ∃ e : ℝ, 0 < e ∧ ∀ a : ℝ, 0 < a → a ≤ P →
      (∃ C : ℝ, 0 < C ∧ ∀ (m r : ℕ) (h y b : ℝ), 0 ≤ h →
        prob Rates.slope (event r h y b (n := m)) ≤ C*h*exp (a*y-e*b)*decay m) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n S : ℕ, 14 ≤ n → 30 ≤ S → ∀ c b : ℝ,
        prob Rates.slope (plunged n c b (S := S)) ≤ C*exp (a*distance n S-e*b)*decay S) := by
  obtain ⟨g⟩ := renewal_exists cert
  obtain ⟨e,he,h⟩ := g.tilted
  refine ⟨e,he,?_⟩
  intro a ha hP
  obtain ⟨f,rfl⟩ := h a ha hP
  exact ⟨f.endpoint,f.uniform le_rfl⟩

theorem all_moments (cert : Grid.Certificate) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t < p → ∃ C : ℝ, 0 < C ∧
      ∀ n, moment ε t n ≤ C * decay n := by
  obtain ⟨ε,hε,H⟩ := critical_moment cert
  refine ⟨ε,hε,?_⟩
  intro t h₁ h₂
  obtain ⟨C,hC,h⟩ := H t h₁ h₂
  exact global_bound decay_pos hC ((eventually_ge_atTop 30).mono h)

end
end Collatz.Weights
