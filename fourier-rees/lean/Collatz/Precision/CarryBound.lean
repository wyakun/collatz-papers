module

public import Collatz.Precision.Statements

/-!
# A finite implication between the two push-forward estimates

For a fixed endpoint class there are at most s+1 possible classes of W.
The cover is pointwise. No distributional assumption on the carry is used.
-/

@[expose] public section

namespace Collatz.Precision

open Finset Fourier Rees Matching GapLaw Classical

noncomputable section

variable {s p b : ℕ} {ε c : ℝ} {d : Law} {Y : Finset ℕ}

/-- A union bound for events on schedules starting at time zero. -/
theorem cover_prob (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s)
    {ι : Type*} (I : Finset ι) (P : Schedule → Prop) (Q : ι → Schedule → Prop)
    (cover : ∀ G : Schedule, G.E 0 = 0 → P G → ∃ j ∈ I, Q j G) :
    prob hs d P ≤ ∑ j ∈ I, prob hs d (Q j) := by
  have hsum := hasSum_sum (s := I) (fun j _ => value_sum he hs hd (Q j))
  rw [← (value_sum he hs hd P).tsum_eq, ← hsum.tsum_eq]
  apply (value_sum he hs hd P).summable.tsum_le_tsum _ hsum.summable
  intro n
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (weight_nn he hd n)
  let f := fun (W : Word) (j : ι) => if Q j (schedule (s+n) W) then (1:ℝ) else 0
  refine le_trans ?_ ((GapLaw.uniform s hs n).mean_sum I f).le
  unfold value Sample.prob
  apply Sample.mean_mono
  intro W hw
  have hn : ∀ j ∈ I, 0 ≤ f W j := by intro j _; unfold f; split <;> norm_num
  split
  · rename_i h
    obtain ⟨j,hj,hQ⟩ := cover _ (Matching.first hw) h
    exact le_trans (by simp [f,hQ] : (1:ℝ) ≤ f W j) (single_le_sum hn hj)
  exact sum_nonneg hn

/-- The j-th candidate is b+(j-1)3^s modulo 2^p, written in naturals. -/
def carryClass (s p b j : ℕ) := (b + M s * (j + (N p - 1))) % N p

theorem carry_cover (hs : 0 < s) (G : Schedule) (h₀ : G.E 0 = 0)
    (hb : Endpoint s p b G) :
    ∃ j ∈ range (s+1), DigitTest s p (carryClass s p b j) G := by
  let j := G.carry s + 1 - Schedule.fixBit (G.u s)
  have hc := G.carry_lt hs
  have hf := Schedule.fixBit_lt (G.u s)
  have hN := N_pos p
  have hj : Schedule.fixBit (G.u s) + (j + (N p - 1)) = G.carry s + N p := by
    unfold j
    omega
  refine ⟨j,mem_range.mpr (by unfold j; omega),?_⟩
  have hy : G.final s ≡ b [MOD N p] := by
    rw [← (Schedule.actual_pair h₀ hs).2.2]
    exact hb
  have h := hy.add_right (M s * (j + (N p - 1)))
  rw [Schedule.final,add_assoc,← mul_add,hj,mul_add,← add_assoc,← G.W_lift] at h
  have hw : G.W s ≡ carryClass s p b j [MOD N p] :=
    ((Nat.add_modEq_left_iff.mpr (dvd_mul_left (N p) (M s))).symm.trans h).trans
      (Nat.mod_modEq _ _).symm
  exact (rees_residue G s p).trans (Int.natCast_modEq_iff.mpr hw)

/-- A digit estimate with relative tolerance c gives a factor (1+c)(s+1)
for every endpoint set, including at p = 0. -/
theorem endpoint_of_digits (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s)
    (hy : Y ⊆ range (N p))
    (hb : ∀ a < N p, |prob hs d (DigitTest s p a) - 1/(N p:ℝ)| ≤ c/(N p:ℝ)) :
    prob hs d (target s p Y) ≤ (1+c)*(s+1)*Y.card/(N p:ℝ) := by
  rw [endpoint_sum he hs hd hy]
  calc
    _ ≤ ∑ _b ∈ Y, ∑ _j ∈ range (s+1), (1+c)/(N p:ℝ) := by
      refine sum_le_sum fun b _ => (cover_prob he hs hd (range (s+1)) (Endpoint s p b)
        (fun j => DigitTest s p (carryClass s p b j)) (carry_cover hs)).trans ?_
      refine sum_le_sum fun j _ => ?_
      have h := (abs_le.mp (hb (carryClass s p b j) (Nat.mod_lt _ (N_pos _)))).2
      rw [add_div]
      linarith only [h]
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring

/-- At tolerance one this gives the original factor 4s of Conjecture 1. -/
theorem rees_one_of_digits (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s)
    (hy : Y ⊆ range (N p))
    (hb : ∀ a < N p, |prob hs d (DigitTest s p a) - 1/(N p:ℝ)| ≤ 1/(N p:ℝ)) :
    prob hs d (target s p Y) ≤ 4*s*Y.card/(N p:ℝ) := by
  refine (endpoint_of_digits he hs hd hy hb).trans ?_
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

end

end Collatz.Precision
