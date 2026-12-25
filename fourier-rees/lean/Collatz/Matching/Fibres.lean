module

public import Collatz.Matching.Positive

/-!
# Conditioning the absolute Fourier sum on any invariant observation

For each nonempty fibre the probability law is uniform on that fibre.
We sum the norms of its normalized transforms with the *original*
probabilities of the fibres. This keeps the absolute value inside the
expectation over the observation.
-/

@[expose] public section

namespace Collatz.Matching.Fibres

open Finset Fourier Rees Classical

noncomputable section

variable {α : Type*} [DecidableEq α] {s d h p F : ℕ} {J : Finset ℕ}

def Stable (J : Finset ℕ) (g : Word → α) : Prop :=
  ∀ j ∈ J, ∀ W, g (turn j W) = g W

abbrev Cell (s d : ℕ) (g : Word → α) := ↥((words s d).image g)

def block (g : Word → α) (t : Cell s d g) :=
  (words s d).filter fun W => g W = t.val

lemma has_word (g : Word → α) (t : Cell s d g) : (block g t).Nonempty := by
  obtain ⟨W,hW,he⟩ := mem_image.mp t.property
  exact ⟨W,mem_filter.mpr ⟨hW,he⟩⟩

def law (g : Word → α) (t : Cell s d g) : Sample Word :=
  Sample.uniform _ (has_word g t)

def mass (g : Word → α) (t : Cell s d g) :=
  ((block g t).card:ℝ) * ((words s d).card:ℝ)⁻¹

lemma mass_nonneg (g : Word → α) (t : Cell s d g) : 0 ≤ mass g t := by
  unfold mass
  positivity

theorem average (hs : 0 < s) (ht : s ≤ d) (g : Word → α) (f : Word → ℝ) :
    ∑ t : Cell s d g, mass g t * (law g t).mean f = (sample hs ht).mean f := by
  let a := ((words s d).card:ℝ)⁻¹
  let b (y : α) := ∑ W ∈ words s d with g W = y, a * f W
  calc
    _ = ∑ t : Cell s d g, b t.val := by
      apply sum_congr rfl
      intro t _
      have hc : (0:ℝ) < (block g t).card := by exact_mod_cast card_pos.mpr (has_word g t)
      change mass g t * (∑ W ∈ block g t, ((block g t).card:ℝ)⁻¹ * f W) =
        ∑ W ∈ block g t, a * f W
      rw [mul_sum]
      apply sum_congr rfl
      intro W _
      change (_ * a) * (_ * _) = _
      field_simp
    _ = ∑ y ∈ (words s d).image g, b y := (sum_subtype _ (fun _ => Iff.rfl) b).symm
    _ = _ := sum_fiberwise_of_maps_to (s := words s d) (t := (words s d).image g)
      (g := g) (fun _ h => mem_image_of_mem g h) (fun W => a * f W)

theorem mass_one (hs : 0 < s) (ht : s ≤ d) (g : Word → α) :
    ∑ t : Cell s d g, mass g t = 1 := by
  simpa only [Sample.mean_const,mul_one] using average hs ht g (fun _ => 1)

variable {g : Word → α}

lemma mem {t : Cell s d g} {W : Word} (hw : W ∈ (law g t).labels) : W ∈ words s d :=
  (mem_filter.mp hw).1

lemma symmetric (hm : DisjointPairs d J) (hg : Stable J g) (t : Cell s d g)
    {j : ℕ} (hj : j ∈ J) : (law g t).Symmetry (turn j) := by
  refine ⟨?_,fun W _ => turn_turn j W,fun _ _ => rfl⟩
  intro W hw
  exact mem_filter.mpr ⟨kept (hm.1 j hj) (mem hw),(hg j hj W).trans (mem_filter.mp hw).2⟩

theorem single (hm : DisjointPairs d J) (hg : Stable J g) (t : Cell s d g)
    {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) (h p : ℕ) (k : ℤ) :
    ‖(law g t).transform (signal (schedule d) s h p) k‖ ≤
      (law g t).mean (fun W => Real.exp (-rate δ * hits J (success (right d h p k) δ W))) := by
  have e := formulaY s d h p k
  exact (law g t).cancel (onY s d h p k) turn J _ hd hu
    (fun _ hj => symmetric hm hg t hj)
    (fun j hj l hl ne _ hw => e.independent (mem hw)
      (hm.1 j hj) (hm.1 l hl) (hm.2 j hj l hl ne))
    (fun _ hw j hj hh => e.successful (mem hw) (hm.1 j hj) hh)

/-- The all-frequency estimate after conditioning. No lower bound on a
fibre mass and no bound on the number of distinct observations are needed. -/
theorem conditional_band (hs : 0 < s) (ht : s ≤ d) (hm : DisjointPairs d J)
    (hg : Stable J g) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) (h p F : ℕ) :
    (∑ t : Cell s d g, mass g t * (law g t).error (signal (schedule d) s h p) F)
      ≤ positive hs ht J h p F δ (rate δ) := by
  simp only [Sample.error,mul_sum,positive]
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  unfold charge
  rw [← average hs ht g]
  exact sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (single hm hg t hd hu h p k) (mass_nonneg g t)

end

end Collatz.Matching.Fibres
