module

public import Collatz.Fluctuations.Point

/-!
# Absolute approximation before taking the degree subsequence
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

/-- Use every possible starting run first. This supplies a common
summable majorant in the proof on the arithmetic subsequence. -/
def lengths (q : ℝ) (b : ℕ) (z : ℕ → ℕ) (t m : ℕ) :=
  if m < bar t ∧ bar t+b ≤ t then (1-q)*hit q (z t) (t-m-b) else 0

variable {q : ℝ} {z : ℕ → ℕ}

lemma lengths_nn (hq : Bias q) (b : ℕ) (z : ℕ → ℕ) (t m : ℕ) :
    0 ≤ lengths q b z t m := by
  unfold lengths
  split
  · exact mul_nonneg hq.compl.1.le (hit_nonneg hq _ _)
  exact le_rfl

lemma lengths_sum (q : ℝ) (b : ℕ) (z : ℕ → ℕ) (t : ℕ) :
    Summable (lengths q b z t) := by
  apply summable_of_ne_finset_zero (s := range (bar t))
  intro m hm
  simp [lengths,mt mem_range.mpr hm]

theorem lengths_le (hq : Bias q) (b : ℕ) (z : ℕ → ℕ) (t : ℕ) :
    ∑' m, lengths q b z t m ≤ 1 := by
  by_cases hh : bar t+b ≤ t
  · rw [tsum_eq_sum (s := range (bar t)) (fun m hm => by simp [lengths,mt mem_range.mpr hm])]
    let f := fun m : ℕ => t-m-b
    have hi : Set.InjOn f (range (bar t) : Set ℕ) := by
      intro i h j h' he
      have hh₁ := mem_range.mp h
      have hh₂ := mem_range.mp h'
      unfold f at he
      omega
    calc
      _ = (1-q)*∑ m ∈ range (bar t), hit q (z t) (f m) := by
        rw [mul_sum]
        exact sum_congr rfl fun m hm => by simp [lengths,hh,mem_range.mp hm,f]
      _ = (1-q)*∑ j ∈ (range (bar t)).image f, hit q (z t) j := by rw [sum_image hi]
      _ ≤ (1-q)*∑ j ∈ range (t+1), hit q (z t) j := by
        apply mul_le_mul_of_nonneg_left _ hq.compl.1.le
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨m,_,rfl⟩ := mem_image.mp hj
          rw [mem_range]
          unfold f
          omega
        exact fun _ _ _ => hit_nonneg hq _ _
      _ ≤ 1 := by rw [waiting]; exact prob_le_one hq _
  simp [lengths,hh]

theorem full_mesh (hq : Bias q) (hl : q < slope) :
    Mesh (fun t => center q*t) (fun t => spread q*√t) := by
  simpa using fine hq hl (show 0 < 1 by decide)

theorem lengths_local (hq : Bias q) (hl : q < slope)
    (hz : Target z) (b : ℕ) (x : ℝ) :
    Tendsto (fun t : ℕ => hist (center q*t) (spread q*√t) (lengths q b z t) x)
      atTop (𝓝 (phi x)) := by
  have hf := full_mesh hq hl
  let m := fun t : ℕ => readout (center q*t) (spread q*√t) x
  have hp : Central q x m := hf.point x
  refine (local_hit hq hp hz b).congr' ?_
  filter_upwards [hf.interior x,remains b,hp.kept hq] with t h hh hk
  rw [hist,ite_eq_left h,lengths,ite_eq_left (And.intro hk hh)]
  unfold remainderLength m
  ring

/-- The normal approximation over all integer lengths, with the
absolute errors summed before taking the limit. -/
theorem all_lengths (hq : Bias q) (hl : q < slope) (hz : Target z) (b : ℕ) :
    Tendsto (fun t => ∑' m, |lengths q b z t m - gaussian (center q*t) (spread q*√t) m|)
      atTop (𝓝 0) :=
  (full_mesh hq hl).absolute (lengths_nn hq b z) (lengths_sum q b z)
    (lengths_le hq b z) (lengths_local hq hl hz b)

end

end Collatz.Fluctuations
