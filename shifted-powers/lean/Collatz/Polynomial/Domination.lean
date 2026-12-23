module

public import Collatz.Polynomial.Frequency

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

variable {K e : ℕ} {r : ℝ} {f : R[X]} {a : R}

/-- Dominated convergence on countably many shells with finitely many
    branches at each level. Bounds are needed only eventually in time. -/
def Controlled (K : ℕ) (G : ℕ → ℕ → ℝ) :=
  ∃ g : ℕ → ℝ, Summable g ∧ ∀ᶠ t in atTop, ∀ k ≥ K, ‖G k t‖ ≤ g k

theorem sum_charts_limit {G : ℕ → ℕ → ℕ → ℝ} {w : ℕ → ℝ} {v : ℕ → ℕ → ℝ}
    (hs : ∀ t, HasSum (fun j => ∑ i ∈ range (2^e), G (K+j) i t) (w t))
    (hl : ∀ k ≥ K, ∀ i, Tendsto (G k i) atTop (𝓝 (v k i)))
    (hb : ∀ i, Controlled K (fun k => G k i)) :
    Tendsto w atTop (𝓝 (∑' j : ℕ, ∑ i ∈ range (2^e), v (K+j) i)) := by
  unfold Controlled at hb
  choose g hg hm using hb
  have H : Summable (fun j : ℕ => ∑ i ∈ range (2^e), g i (K+j)) := by
    generalize 2^e = n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [sum_range_succ]
      apply ih.add
      exact ((summable_nat_add_iff K).mpr (hg n)).congr fun j => by rw [add_comm j]
  have hd : ∀ᶠ t in atTop, ∀ j : ℕ,
      ‖∑ i ∈ range (2^e), G (K+j) i t‖ ≤ ∑ i ∈ range (2^e), g i (K+j) := by
    have H' := (eventually_all_finset (range (2^e))).mpr (fun i _ => hm i)
    filter_upwards [H'] with t ht j
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => ht i hi _ (by omega))
  have he := tendsto_tsum_of_dominated_convergence
    (f := fun t j => ∑ i ∈ range (2^e), G (K+j) i t)
    (g := fun j => ∑ i ∈ range (2^e), v (K+j) i) H
    (fun j => tendsto_finsetSum _ (fun i _ => hl _ (by omega) i)) hd
  exact he.congr (fun t => (hs t).tsum_eq)

theorem sum_charts_zero {G : ℕ → ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (hs : ∀ t, HasSum (fun j => ∑ i ∈ range (2^e), G (K+j) i t) (w t))
    (hl : ∀ k ≥ K, ∀ i, Tendsto (G k i) atTop (𝓝 0))
    (hb : ∀ i, Controlled K (fun k => G k i)) :
    Tendsto w atTop (𝓝 0) := by
  simpa using sum_charts_limit (v := fun _ _ => 0) hs hl hb

theorem sum_charts_exists {G : ℕ → ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (hs : ∀ t, HasSum (fun j => ∑ i ∈ range (2^e), G (K+j) i t) (w t))
    (hl : ∀ k ≥ K, ∀ i, ∃ c, Tendsto (G k i) atTop (𝓝 c))
    (hb : ∀ i, Controlled K (fun k => G k i)) :
    ∃ c, Tendsto w atTop (𝓝 c) := by
  choose! v hv using hl
  exact ⟨_,sum_charts_limit (v := v) hs hv hb⟩

theorem scaled_layers (f : R[X]) (d : Condition) (K e : ℕ) (a : R) (t : ℕ) (s : ℝ) :
    HasSum (fun j => ∑ i ∈ range (2^e),
      s * massAt f d (K+j+1+e) (branch a (K+j) i) t) (s * massAt f d K a t) := by
  simpa only [layer,mul_sum] using (layers f d K e a t).mul_left s

end

end Collatz.Local
