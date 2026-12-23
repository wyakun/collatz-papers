module

public import Collatz.Bridge.Term
public import Collatz.Bridge.Test

/-!
# The two ends of the marked-step sum
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Filter Rates
open scoped Topology

variable {I : Type*} {F : Filter I} {D : Line} {A : ℝ} {n : I → ℕ} {x : I → ℝ}

lemma term_limit_aux (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (hx : ∀ i, x i ≤ A) (hl : ∀ i, D.Compatible (n i) (x i)) (j : ℕ) :
    Tendsto (fun i => rt (n i-j) * D.term j (n i-j) (x i) -
      density D.q * D.part (x i) j) F (𝓝 0) := by
  let f (i : I) (u : ℝ) := rt (n i-j) * D.atom D.q (n i-j) (x i-u)
  have hs (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in F, ∀ u ∈ D.strip j (x i), |f i u - density D.q| ≤ ε := by
    filter_upwards [hn.eventually (eventually_ge_atTop j),
      ((sub_grows j).comp hn).eventually (local_limit hD A he)] with i hi h₀ u hu
    obtain ⟨hu₁,hu₂,hu₃⟩ := mem_strip.mp hu
    have hc := (hl i).sub (level_compatible hu₁) hi
    exact (h₀ (x i-u) hc (by rw [abs_of_pos (sub_pos.mpr hu₃)]; linarith [hx i])).le
  have ht := strip_tests hD ha hx j f (fun _ _ => density D.q) hs
  apply ht.congr'
  apply Eventually.of_forall
  intro i
  simp only [term,part,mul_sum,f]
  congr 1
  · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · exact sum_congr rfl fun _ _ => mul_comm _ _

lemma term_limit (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (hx : ∀ i, x i ≤ A) (hl : ∀ i, D.Compatible (n i) (x i)) (j : ℕ) :
    Tendsto (fun i => rt (n i) * D.term j (n i-j) (x i) -
      density D.q * D.part (x i) j) F (𝓝 0) := by
  have hc := density_pos hD.1
  have hb : ∀ᶠ i in F, |density D.q * D.part (x i) j| ≤
      density D.q * (stripCost D.q A * decay j) := by
    apply Eventually.of_forall
    intro i
    rw [abs_of_nonneg (mul_nonneg hc.le (part_nonneg hD _ _))]
    exact mul_le_mul_of_nonneg_left (part_le hD ha (hx i) j) hc.le
  have ht := moving_scale ((rt_ratio j).comp hn) (term_limit_aux hD ha hn hx hl j) hb
  apply ht.congr'
  apply Eventually.of_forall
  intro i
  dsimp
  rw [← mul_assoc,div_mul_cancel₀ _ (rt_pos _).ne',one_mul]

lemma other_limit (hD : D.Regular) (ha : 0 ≤ A) (hn : Tendsto n F atTop)
    (hx : ∀ i, x i ≤ A) (j : ℕ) :
    Tendsto (fun i => rt (n i) * D.term (n i-j) j (x i)) F (𝓝 0) := by
  have hr := (tendsto_natCast_atTop_iff (R := ℝ)).mpr ((sub_grows j).comp hn)
  have ht := (hr.atTop_add (tendsto_const_nhds (x := 1))).const_div_atTop
    (localCost D.q A / rt j)
  apply small_of_abs ht
  filter_upwards [hn.eventually (eventually_ge_atTop (2*j))] with i hi
  rw [abs_of_nonneg (mul_nonneg (rt_pos _).le (term_nonneg hD _ _ _))]
  exact far_term hD ha (hx i) hi

end Collatz.Bridge.Line
