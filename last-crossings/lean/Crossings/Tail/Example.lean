module
public import Crossings.Tail.Limit
public import Crossings.Finite.Examples

/-! A length-three example with one shared parameter and zero coefficient height. -/
@[expose] public section
noncomputable section
namespace Crossings.Tail
open Crossings.Finite Filter External
open Crossings.PrescriptionBridge (Initial)
open scoped Classical Topology

/-- The background is 011. Its affine map fixes -10, and the two
intermediate rational states are -5 and -7. -/
theorem three_phases :
    block 3 2 none 0 = 0 ∧ block 3 2 none 1 = 1 ∧ block 3 2 none 2 = 1 ∧
    fixed 3 2 = -10 ∧ phase 3 2 0 = -10 ∧ phase 3 2 1 = -5 ∧ phase 3 2 2 = -7 := by
  norm_num [phase, fixed, intercept, ones, Fin.sum_univ_succ, block, hole]
  erw [Fin.sum_univ_two]
  norm_num

def threeFormat : Format where
  d := 1
  M := 3
  P := {⟨2,Nat.prime_two⟩, ⟨3,Nat.prime_three⟩, ⟨5,Nat.prime_five⟩, ⟨7,Nat.prime_seven⟩}

theorem three_full : FullFormat threeFormat := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem three_support : PhaseSupport threeFormat 3 2 := by
  intro r _ p hp
  obtain ⟨_,_,_,_,h₀,h₁,h₂⟩ := three_phases
  have h : (phase 3 2 r).num.natAbs ∣ 70 ∧ (phase 3 2 r).den = 1 := by
    fin_cases r <;> simp only [Fin.zero_eta, Fin.reduceFinMk,h₀,h₁,h₂] <;> decide
  have hd : p.val ∣ 2 * (5 * 7) := by
    rcases hp with hd|hd
    · exact hd.trans h.1
    · rw [h.2] at hd
      exact hd.trans (one_dvd _)
  rw [p.prop.dvd_mul, p.prop.dvd_mul, Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_five,
    Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_seven] at hd
  rcases hd with h|h|h
  · rw [show p = ⟨2,Nat.prime_two⟩ from Subtype.ext h]
    exact three_full.two
  · rw [show p = ⟨5,Nat.prime_five⟩ from Subtype.ext h]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  · rw [show p = ⟨7,Nat.prime_seven⟩ from Subtype.ext h]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

/-- Least prime list under the two hypotheses used by the periodic-tail argument. -/
theorem three_primes_minimal {C : Format} (f : FullFormat C) (s : PhaseSupport C 3 2) :
    threeFormat.P ⊆ C.P := by
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := three_phases
  have a := s 1
  have b := s 2
  rw [h₁] at a
  rw [h₂] at b
  refine Finset.insert_subset f.two (Finset.insert_subset f.three
    (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)))
  · exact a (by decide) ⟨5,Nat.prime_five⟩ (by decide)
  · exact b (by decide) ⟨7,Nat.prime_seven⟩ (by decide)

/-- One sequence of windows works for all three modes, every positive
arity and every nonnegative vanishing tolerance, including zero. -/
theorem three_limit (st : Schlickewei)
    (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)
    {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    ∃ x : ℕ → ℕ, Initial x 3 2 z ∧
      ∀ (mode : Mode) (k : ℕ), 0 < k →
      ∀ β : ℕ → ℝ, Tendsto β atTop (𝓝 0) → (∀ᶠ N in atTop, 0 ≤ β N) →
      Tendsto (fraction mode k threeFormat x 3 (β ∘ duration 3)) atTop (𝓝 (z^k)) := by
  have rise : 1/gamma < ((2:ℕ):ℝ) / ((3:ℕ):ℝ) := by
    rw [div_lt_iff₀ gamma_pos]
    push_cast
    linarith [gamma_double]
  obtain ⟨x,hx,lim⟩ := initial_segment_limit st np (by decide : 0 < 3) rise (by norm_num) hz
  exact ⟨x,hx,fun mode k hk β tb hb =>
    lim mode k hk threeFormat three_full β tb (.inr ⟨three_support,hb⟩)⟩

end Crossings.Tail
