module
public import Crossings.Tail.Signed
public import Crossings.Finite.Minimum

/-! Sharpness of the two-endpoint level bound. -/
@[expose] public section
noncomputable section
namespace Crossings.Tail
open Crossings.Finite Finset Function Filter
open scoped Classical Topology

variable {N i k : ℕ} {C : Format} {β c : ℝ}

/-- The all-odd trajectory, including its terminal point. -/
theorem all_odd_formula (hi : i ≤ N) :
    step^[i] (2^N-1) + 1 = 2^(N-i)*3^i := by
  induction i with
  | zero =>
    have h : 0 < 2^N := by positivity
    simpa using Nat.sub_add_cancel h
  | succ i ih =>
    have e := ih (by omega)
    rw [show N-i = N-(i+1)+1 by omega, pow_succ, mul_right_comm] at e
    rw [iterate_succ_apply', step, pow_succ, ← mul_assoc]
    split <;> omega

theorem all_odd_parity (hi : i < N) :
    step^[i] (2^N-1) % 2 = 1 := by
  have e := all_odd_formula hi.le
  rw [show N-i = N-(i+1)+1 by omega, pow_succ, mul_right_comm] at e
  omega

theorem all_odd_bits (hi : i ≤ N) :
    bits (step^[i] (2^N-1)) = N + (gamma-1)*i := by
  have h := Geometry.log_two_pos
  have e : (step^[i] (2^N-1):ℝ) + 1 = 2^(N-i)*3^i := by
    exact_mod_cast all_odd_formula hi
  rw [bits,e,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Nat.cast_sub hi,gamma]
  field_simp
  ring

theorem all_odd_min (N : ℕ) : bitMin (2^N-1) N = N := by
  apply le_antisymm
  · exact (bitMin_le _ (Nat.zero_le N)).trans
      (by rw [all_odd_bits (Nat.zero_le N)]; simp)
  · obtain ⟨i,hi,e⟩ := (bitMin_spec (2^N-1) N).1
    dsimp only at e
    rw [← e, all_odd_bits hi.2]
    exact le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr gamma_range.1.le) (Nat.cast_nonneg i))

theorem all_odd_end (N : ℕ) : bits (step^[N] (2^N-1)) = gamma*N := by
  rw [all_odd_bits le_rfl]
  ring

theorem all_odd_band (hN : 0 < N) : Band (2^N-1) N N (gamma*N) := by
  refine ⟨(all_odd_min N).le, ?_,(all_odd_end N).ge⟩
  exact lt_mul_of_one_lt_left (by positivity) gamma_range.1

theorem all_odd_obstruction (f : FullFormat C) (N : ℕ) (B : Finset ℂ) (hb : 0 ≤ β) :
    Obstruction C B (β*N) (2^N-1) N 0 := by
  intro i _ hi
  have h : Power C ((2:ℂ)^(N-i)*3^i) := by
    have a : Power C ((3:ℂ)^i / 2^0) := f.primes 0 i
    have b : Power C ((3:ℂ)^0 / 2^(N-i)) := f.primes (N-i) 0
    simpa [div_eq_mul_inv,mul_comm] using a.div b
  refine ⟨_,1,h,.inl rfl,-1,offset_height (by simp; positivity) _,?_⟩
  have e : (step^[i] (2^N-1):ℂ) + 1 = 2^(N-i)*3^i := by
    exact_mod_cast all_odd_formula hi.le
  rw [← e]
  simp

/-- Every ordered tuple fails, for every convention and even with no parameters. -/
theorem all_odd_count (mode : Mode) (f : FullFormat C)
    (hk : 0 < k) (hN : 0 < N) (B : Finset ℂ) (hb : 0 ≤ β) :
    mode.count k C (2^N-1) N N (gamma*N) β B = 0 := by
  have e : levels (N:ℝ) N = ∅ := by
    ext m
    simp only [mem_levels, notMem_empty, iff_false]
    exact fun h => h.1.not_ge h.2.le
  have cut : bits (step^[0] (2^N-1)) ≤ N := by
    rw [all_odd_bits (Nat.zero_le N)]
    simp
  apply Nat.eq_zero_of_le_zero
  apply (mode.sandwich k C B (all_odd_band hN) hb).2.trans
  apply (exactCount_cut k f (all_odd_band hN) (Nat.zero_le N) cut
    (all_odd_obstruction f N B hb)).trans
  simp [e,zero_pow hk.ne']

theorem all_odd_pos (hN : 0 < N) : 0 < 2^N - 1 := by
  have h : 1 < (2:ℕ)^N := one_lt_pow₀ (by decide) hN.ne'
  omega

/-- Increasing the multiplier of b in the two-endpoint level bound fails
at every positive window length and for every nonnegative tolerance. -/
theorem all_odd_sharpness (mode : Mode) (f : FullFormat C)
    (hk : 0 < k) (hc : 1/gamma < c) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ N : ℕ, 0 < N →
      0 < 2^N - 1 ∧ Band (2^N-1) N N (gamma*N) ∧
      ∀ β : ℝ, 0 ≤ β → ∀ B : Finset ℂ,
        (mode.count k C (2^N-1) N N (gamma*N) β B : ℝ) <
          max (c*(gamma*N)-N-τ*N) 0 ^ k := by
  have gp := zero_lt_one.trans gamma_range.1
  have hp := (div_lt_iff₀ gp).mp hc
  refine ⟨(c*gamma-1)/2,by linarith,?_⟩
  intro N hN
  refine ⟨all_odd_pos hN, all_odd_band hN, ?_⟩
  intro β hb B
  rw [all_odd_count mode f hk hN B hb, Nat.cast_zero]
  apply pow_pos
  apply lt_max_of_lt_left
  have p : 0 < (c*gamma-1)*N := mul_pos (by linarith) (by positivity)
  linarith

/-- The shorter initial odd run from §1 also satisfies both endpoint
conditions of the date theorem, with ε = 1/4. -/
theorem shorter_run {N : ℕ} (hn : 8 ≤ N) :
    let A := 3*N/4
    let x := 2^A-1
    0 < x ∧ (∀ i < A, step^[i] x % 2 = 1) ∧
      bits x ≤ (1-1/4)*N ∧ (1/4)*N ≤ bits (step^[N] x) := by
  let A := 3*N/4
  have ap : 0 < A := by unfold A; omega
  have an : A ≤ N := by unfold A; omega
  have lo : (5:ℝ)*N ≤ 8*A := by
    exact_mod_cast (show 5*N ≤ 8*A by unfold A; omega)
  have hi : (4:ℝ)*A ≤ 3*N := by
    exact_mod_cast (show 4*A ≤ 3*N by unfold A; omega)
  refine ⟨all_odd_pos ap,fun _ h => all_odd_parity h,?_,?_⟩
  · have aux := all_odd_bits (Nat.zero_le A)
    simp only [iterate_zero_apply,Nat.cast_zero,mul_zero,add_zero] at aux
    change bits (2^A-1) ≤ _
    linarith
  · have rate := (bits_rates (2^A-1) an).1
    rw [all_odd_end] at rate
    have p : (A:ℝ) < gamma*A := lt_mul_of_one_lt_left (by positivity) gamma_range.1
    change _ ≤ bits (step^[N] (2^A-1))
    linarith

end Crossings.Tail
