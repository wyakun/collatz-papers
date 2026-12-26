module

public import Records.Counterexamples
public import Records.GapLists

/-! Section 1. The two orders on inverse histories differ even on words with expanding prefixes. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Examples

open Starts Squares.Distances
variable {X Y Z n k : ℕ} {g f b m : ℝ}

/-- A strict advantage in the gain persists under a common suffix.
In case of equality the same holds for a strict advantage in intercept. -/
lemma FirstGain.before (q : Path Z Y k f b)
    (h : FirstGain (n+k) Y (g*f) (m*f+b)) : FirstGain n Z g m := by
  intro x i d a p hi
  rcases h (p.append q) (Nat.add_le_add_right hi k) with h₁|⟨h₁,h₂⟩
  · exact .inl ((mul_lt_mul_iff_left₀ q.gain_pos).mp h₁)
  exact .inr ⟨mul_right_cancel₀ q.gain_pos.ne' h₁,
    (mul_le_mul_iff_left₀ q.gain_pos).mp (le_of_add_le_add_right h₂)⟩

lemma actual_data (p : Path X Y n g b) :
    U^[n] X = Y ∧ growth n X = g ∧ intercept n X = b := by
  obtain ⟨d,hd,hc,hg,_⟩ := p.encode
  rw [count_bits] at hc
  have hs := time_eq p.start_odd hc (by rw [hd]; exact p.end_odd)
  have he := (time_data p.start_odd n).1.symm.trans (by rw [hs,hd])
  have hp := path_actual p.start_odd n
  rw [he] at hp
  exact ⟨he,by rw [actual_growth p.start_odd,hs,hg],hp.same_input p⟩

lemma FirstGain.inherit (hx : X%2=1)
    (h : FirstGain (n+k) (U^[n+k] X) (growth (n+k) X) (intercept (n+k) X)) :
    FirstGain n (U^[n] X) (growth n X) (intercept n X) := by
  have hg : growth (n+k) X = growth n X * growth k (U^[n] X) := by
    rw [growth,time_add,rate_split,(time_data hx n).1]; rfl
  have hb : intercept (n+k) X = intercept n X * growth k (U^[n] X) +
      intercept k (U^[n] X) := by
    rw [intercept,time_add,bias_split,(time_data hx n).1]; rfl
  rw [Nat.add_comm n k,iterate_add_apply,Nat.add_comm k n,hg,hb] at h
  exact h.before (path_actual (odd_iter hx n) k)

lemma expanding (hx : X%2=1)
    (h : ∀ i : Fin n, 2^time (i.val+1) X < 3^(i.val+1)) (hk : 0 < k) (hle : k ≤ n) :
    1 < growth k X := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [actual_growth hx,one_lt_div (by positivity)]
  exact_mod_cast h ⟨j,hle⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

/-- The seven-gap example. All nonempty prefixes expand and set records. -/
theorem record_prefixes :
    itinerary 7 543 = [1,1,1,1,2,2,3] ∧
    (∀ k, 0 < k → k ≤ 7 → 1 < growth k 543 ∧ retained k 0 543) ∧
    ¬FirstGain 7 (U^[7] 543) (growth 7 543) (intercept 7 543) := by
  obtain ⟨hp,hr,hg⟩ := record_only
  obtain ⟨he,h₁,h₂⟩ := actual_data hp
  refine ⟨by decide +kernel,?_,by rwa [he,h₁,h₂]⟩
  intro k hk hl
  refine ⟨expanding hp.start_odd (n := 7) (by decide +kernel) hk hl,?_⟩
  apply retained_prefix (k := 7-k) hk
  rw [Nat.add_sub_of_le hl,retained,he,h₁,h₂]
  exact ⟨hp.start_odd,hr⟩

/-- The ten-gap example. Every nonempty prefix expands and wins in
gain-first order, but the full word loses to a shorter intercept. -/
theorem gain_prefixes :
    itinerary 10 51327 = [1,1,1,1,1,1,2,3,1,3] ∧
    (∀ k, 0 < k → k ≤ 10 → 1 < growth k 51327 ∧
      FirstGain k (U^[k] 51327) (growth k 51327) (intercept k 51327)) ∧
    ¬retained 10 0 51327 := by
  obtain ⟨hp,hg,hr⟩ := gain_only
  obtain ⟨he,h₁,h₂⟩ := actual_data hp
  refine ⟨by decide +kernel,?_,?_⟩
  · intro k hk hl
    refine ⟨expanding hp.start_odd (n := 10) (by decide +kernel) hk hl,?_⟩
    apply FirstGain.inherit (k := 10-k) hp.start_odd
    rwa [Nat.add_sub_of_le hl,he,h₁,h₂]
  rw [retained,he,h₁,h₂]
  exact fun h => hr h.2

end Examples

end
end Collatz.B2
