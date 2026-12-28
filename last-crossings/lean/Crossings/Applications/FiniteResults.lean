module
public import Crossings.Applications.Last
public import Crossings.Finite.Random

/-! The two uniform counts, the refinements, the minimax formula and the Bernoulli example. -/
@[expose] public section
noncomputable section
namespace Crossings.Finite
open Filter Arithmetic External Geometry Real MeasureTheory

open scoped Topology
variable {U : Ultrafilter ℕ}

variable (st : Schlickewei) (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)
include st np


variable {k m : ℕ} {τ ε L κ ξ ρ : ℝ}

/-- Theorem 1.1, with simultaneous choices of the tolerance and the
threshold in the two parts. The estimates even hold for arbitrary ε. -/
theorem shortfinite (hk : 0 < k) (C : Format) (s : ℕ) (ε : ℝ) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀,
      LevelBound k C s false gamma τ unconditioned β N₀ ∧
      DateBound k C s (ε/gamma) τ (endpointHyp ε) β N₀ :=
  Lawful.shortfinite (Window.lawful st np) hk C s ε ht

theorem bounded_power (hk : 0 < k) (C : Format) (s : ℕ) (ht : 0 < τ)
    (hm : 1 < m) (odd : Odd m) (L : ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀,
      LevelBound k C s true gamma τ (starts (boundedHyp m L)) β N₀ ∧
      DateBound k C s (1/gamma) τ (boundedHyp m L) β N₀ :=
  (Window.boundedLaw st np hm odd).shortfinite hk C s ht

theorem shifted_power (hk : 0 < k) (C : Format) (s : ℕ) (ht : 0 < τ)
    (hm : 1 < m) (odd : Odd m) (hr : 0 < ρ) (P : Finset Pr) (L : ℝ) (r : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀,
      LevelBound k C s true gamma τ (starts (shiftHyp m ρ P L r)) β N₀ ∧
      DateBound k C s (1/gamma) τ (shiftHyp m ρ P L r) β N₀ :=
  (Window.shiftedLaw st np hm odd hr).shortfinite hk C s ht

/-- Theorem 6.1 for the three counting conventions, including the
existence of the inner limits at every fixed parameter bound. -/
theorem optimal_count {x N : ℕ → ℕ} (W : Window U (size N) N x)
    {a b : ℕ → ℝ} {A D : ℝ} {C : Format} (mode : Mode)
    (hk : 0 < k) (f : FullFormat C)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))
    (lo : Ends U N a A) (hi : Ends U N b D) (ad : A < D) :
    (∀ s : ℕ, Tendsto (mode.F U k C x N a b s) (𝓝[>] 0)
      (𝓝 (mode.inner U k C x N a b s))) ∧
    Tendsto (mode.inner U k C x N a b) atTop
      (𝓝 ((volume.real (W.G W.Shadow ∩ Set.Ioo A D) / log 2)^k)) :=
  (W.limitLaw st np).minimax mode hk f band lo hi ad

/-- Corollary 6.2 with the same positive value for η and β. -/
theorem parity_bound (hk : 0 < k) (C : Format) (s : ℕ)
    (L : ℝ) (p : 0 < κ) (hξ : ξ ≤ 1-1/gamma) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀, LevelBound k C s false (gamma*(1-ξ)) τ
      (speedHyp L κ ξ) β N₀ :=
  Lawful.speed (Window.lawful st np) hk C s L p hξ ht

theorem parity_bounded (hk : 0 < k) (C : Format) (s : ℕ)
    (p : 0 < κ) (hξ : ξ ≤ 1-1/gamma) (ht : 0 < τ)
    (hm : 1 < m) (odd : Odd m) (L : ℝ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀, LevelBound k C s true (gamma*(1-ξ)) τ
      (startWords (boundedHyp m L) κ ξ) β N₀ :=
  (Window.boundedLaw st np hm odd).speed hk C s p hξ ht

theorem parity_shifted (hk : 0 < k) (C : Format) (s : ℕ)
    (p : 0 < κ) (hξ : ξ ≤ 1-1/gamma) (ht : 0 < τ)
    (hm : 1 < m) (odd : Odd m) (hr : 0 < ρ) (P : Finset Pr) (L : ℝ) (r : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀, LevelBound k C s true (gamma*(1-ξ)) τ
      (startWords (shiftHyp m ρ P L r) κ ξ) β N₀ :=
  (Window.shiftedLaw st np hm odd hr).speed hk C s p hξ ht

theorem parity_endpoint (hk : 0 < k) (C : Format) (s : ℕ) (L : ℝ) (p : 0 < κ) :
    FullLength k C s L κ :=
  Lawful.full (Window.lawful st np) hk C s L p

/-- Proposition 6.3. One probability-one event works simultaneously in
the test data and over every vanishing sequence of tolerances. -/
theorem random_prefixes {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → Fin 2} {p : ℝ}
    (h : Bernoulli μ X p) (hp : 1/gamma < p) (p1 : p < 1) :
    ∀ᵐ ω ∂μ, ∀ x : ℕ → ℕ, (∀ N, Representative X ω N (x N)) →
      Tendsto (fun N => rise (x N) N / (N:ℝ)) atTop (𝓝 (gamma*p-1)) ∧
      ∀ k : ℕ, 0 < k → ∀ (C : Format) (s : ℕ) (β : ℕ → ℝ),
        Tendsto β atTop (𝓝 0) →
        Tendsto (fun n => (worstLevels k C s (x n) n (β n):ℝ) /
          ((bandLevels (x n) n).card:ℝ)^k) atTop (𝓝 1) :=
  Lawful.random (Window.lawful st np) h hp p1

/-- The two bounds from the introduction, with the tuple counts and
the common tolerance and threshold displayed. -/
theorem finite_trajectories (hk : 0 < k) (C : Format) (s : ℕ) (ε : ℝ) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℕ, 0 < x →
      ∀ B : Finset ℂ, B.card ≤ s →
        (∀ a b : ℝ, Band x N a b →
          (max (b/gamma-a-τ*N) 0)^k ≤ (levelCount k C B x N a b β : ℝ)) ∧
        (bits x ≤ (1-ε)*N → ε*N ≤ bits (step^[N] x) →
          (max (ε/gamma-τ) 0)^k * (N:ℝ)^k ≤ (dateCount k C B x N β : ℝ)) := by
  obtain ⟨β,p,N₀,l,d⟩ := shortfinite st np hk C s ε ht
  exact ⟨β,p,N₀,fun N hn x hx B hb => ⟨fun a b h => l N hn x hx a b h trivial B hb,
    fun h e => d N hn x hx ⟨h,e⟩ B hb⟩⟩

/-- The two explicit sequences of odd-power starts in the introduction. -/
theorem power_examples (hk : 0 < k) (C : Format) (s : ℕ) (ht : 0 < τ) :
    ∀ y ∈ ({(fun n => 3^n-1),(fun n => 3^n-2^n)} : Set (ℕ → ℕ)),
      ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∀ B : Finset ℂ, B.card ≤ s →
          (∀ a b, Band (y N) N a b → a = bitMin (y N) N →
            (max ((b-a)/gamma-τ*N) 0)^k ≤ (levelCount k C B (y N) N a b β : ℝ)) ∧
          (max (1/gamma-τ) 0)^k * (N:ℝ)^k ≤ (dateCount k C B (y N) N β : ℝ) := by
  intro y hy
  have h : ∃ F, DiscountLaw F ∧ ∀ n : ℕ, 0 < n → 0 < y n ∧ F (y n) n := by
    rcases Set.mem_insert_iff.mp hy with rfl | h
    · refine ⟨boundedHyp 3 1,Window.boundedLaw st np (by decide) (by decide),fun n hn =>
        ⟨Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (3:ℕ)) hn.ne'),bounded_example hn⟩⟩
    · rw [Set.mem_singleton_iff] at h
      subst y
      refine ⟨shiftHyp 3 _ {two} 1 1,
        Window.shiftedLaw st np (by decide) (by decide) shift_example_pos,fun n hn =>
          ⟨Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide : 2 < (3:ℕ)) hn.ne'),shift_example hn⟩⟩
  obtain ⟨F,law,f⟩ := h
  obtain ⟨β,p,N₀,l,d⟩ := law.shortfinite hk C s ht
  refine ⟨β,p,N₀+1,?_⟩
  intro N hn B hb
  obtain ⟨pos,ok⟩ := f N (by omega)
  exact ⟨fun a b h ha => l N (by omega) _ pos a b h ⟨ok,ha⟩ B hb,
    d N (by omega) _ pos ok B hb⟩

end Crossings.Finite
