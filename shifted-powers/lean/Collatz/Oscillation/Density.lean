module

public import Collatz.Oscillation.Curve

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

lemma phase_unique {k : ℕ} (h : x = (k:ℝ)-n*Rates.slope)
    (hp : 0 < x) (hl : x ≤ 1) : phase n = x := by
  have h₁ : bar n ≤ k := (bar_iff _ _).mpr (by linarith)
  have h₂ : k ≤ bar n := by
    by_contra! h'
    have he : (bar n:ℝ)+1 ≤ k := by exact_mod_cast h'
    linarith [bar_gt n]
  rw [phase_form,Nat.le_antisymm h₁ h₂,h]

lemma phase_plus (m n : ℕ) (h : phase m + phase n ≤ 1) :
    phase (m+n) = phase m + phase n := by
  apply phase_unique (k := bar m + bar n) _ (add_pos (phase_pos _) (phase_pos _)) h
  simp only [phase_form,Nat.cast_add]
  ring

lemma phase_wrap (m n : ℕ) (h : 1 < phase m + phase n) :
    phase (m+n) = phase m + phase n - 1 := by
  apply phase_unique (k := bar m + bar n - 1) _ (sub_pos.mpr h)
    (by linarith [phase_lt m,phase_lt n])
  have hk : 1 ≤ bar m + bar n := by unfold bar; omega
  rw [Nat.cast_sub hk]
  simp only [phase_form,Nat.cast_one,Nat.cast_add]
  ring

lemma phase_add (m n : ℕ) :
    phase (m+n) = phase m + phase n ∨ phase (m+n) = phase m + phase n - 1 :=
  (le_or_gt _ _).imp (phase_plus m n) (phase_wrap m n)

lemma tau_mem (n : ℕ) : tau n ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨phase_pos _,phase_lt_one (Nat.succ_pos _)⟩

lemma tau_injective : Function.Injective tau := fun _ _ h =>
  Nat.succ.inj (phase_distinct h)

lemma short_turn {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ (phase k < ε ∨ 1-phase k < ε) := by
  obtain ⟨x,_,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq (x := tau)
    (fun n => Set.Ioo_subset_Icc_self (tau_mem n))
  have hh := (h.sub (h.comp (tendsto_add_atTop_nat 1))).abs
  rw [sub_self,abs_zero] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (Iio_mem_nhds he)).exists
  change |phase (φ n+1) - phase (φ (n+1)+1)| < ε at hn
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hn
  have hp : φ n < φ (n+1) := hφ (Nat.lt_succ_self _)
  let k := φ (n+1) - φ n
  have hk : φ n+1+k = φ (n+1)+1 := by unfold k; omega
  refine ⟨k,by unfold k; omega,?_⟩
  rcases phase_add (φ n+1) k with h|h <;> rw [hk] at h
  · left; linarith
  right; linarith

lemma multiple_in (ha : 0 ≤ a) (hx : 0 < x) (hg : x < b-a) :
    ∃ l : ℕ, 0 < l ∧ a < l*x ∧ l*x < b := by
  let t := ⌊a/x⌋₊
  have hl : (t:ℝ)*x ≤ a := (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  have hu : a < ((t:ℝ)+1)*x := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
  exact ⟨t+1,by omega,by simpa using hu,by push_cast; linarith⟩

/-- A short turn of the circle, in either direction, reaches any open interval. -/
theorem tau_dense (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ i, a < tau i ∧ tau i < b := by
  obtain ⟨k,hk,h|h⟩ := short_turn (sub_pos.mpr hab)
  · obtain ⟨l,hl,h₁,h₂⟩ := multiple_in ha (phase_pos k) h
    have he : phase (l*k) = l*phase k := by
      apply phase_unique (k := l * bar k) _ (ha.trans_lt h₁) (h₂.le.trans hb)
      rw [phase_form,Nat.cast_mul,Nat.cast_mul]
      ring
    exact ⟨l*k-1,by rw [tau,Nat.sub_add_cancel (Nat.mul_pos hl hk),he]; exact h₁,
      by rw [tau,Nat.sub_add_cancel (Nat.mul_pos hl hk),he]; exact h₂⟩
  obtain ⟨l,hl,h₁,h₂⟩ := multiple_in (a := 1-b) (b := 1-a) (by linarith)
    (sub_pos.mpr (phase_lt_one hk)) (by linarith)
  have he : phase (l*k) = 1-l*(1-phase k) := by
    apply phase_unique (k := 1+l*(bar k-1)) _ (by linarith) (by linarith)
    rw [phase_form,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub (by unfold bar;omega : 1 ≤ bar k),Nat.cast_one]
    ring
  exact ⟨l*k-1,by rw [tau,Nat.sub_add_cancel (Nat.mul_pos hl hk),he]; linarith,
    by rw [tau,Nat.sub_add_cancel (Nat.mul_pos hl hk),he]; linarith⟩

lemma turn_indicator (i k : ℕ) :
    (if tau (i+k+1) < tau k then (1:ℝ) else 0) = tau i + tau k - tau (i+k+1) := by
  have he : tau (i+k+1) = tau i + tau k ∨ tau (i+k+1) = tau i + tau k - 1 := by
    simpa only [tau,show i+1+(k+1) = i+k+1+1 by omega] using phase_add (i+1) (k+1)
  rcases he with h|h
  · rw [ite_eq_right (by linarith [(tau_mem i).1]),h,sub_self]
  rw [ite_eq_left (by linarith [(tau_mem i).2])]
  linarith

end

end Collatz.Oscillation
