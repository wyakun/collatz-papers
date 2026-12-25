module

public import Collatz.Rees.ProjectionBound

/-!
# A real test inside a single arithmetic box
-/

@[expose] public section

namespace Collatz.Rees

open Finset Function Fourier

noncomputable section

variable {I : Type*} (P : Sample I)
    {F k t : ℕ} {R d l u : ℝ}

lemma box_bounds {k r : ℕ} {x : ℝ} (hk : 0 < (k:ℝ)) (hr : r < k)
    (h₁ : 0 ≤ x) (h₂ : x < 1) : 0 ≤ (r+x)/k ∧ (r+x)/k ≤ 1 := by
  refine ⟨by positivity,(div_le_one hk).mpr ?_⟩
  have h : (r:ℝ)+1 ≤ k := by exact_mod_cast (show r+1 ≤ k from hr)
  linarith

lemma box_slice {r : ℕ} {x : ℝ} (hk : 0 < (k:ℝ))
    (h₁ : 0 ≤ x) (h₂ : x < 1) (hl : 0 ≤ l) (hu : l+u ≤ 1)
    (ha : (t+l)/k < (r+x)/k) (hb : (r+x)/k < (t+l)/k + u/k) :
    r=t ∧ l<x ∧ x<l+u := by
  rw [div_lt_div_iff_of_pos_right hk] at ha
  rw [← add_div,div_lt_div_iff_of_pos_right hk] at hb
  have he : r=t := by
    apply (part_of_box hk h₁ h₂).mpr
    rw [← add_div,div_le_div_iff_of_pos_right hk,div_lt_div_iff_of_pos_right hk]
    constructor <;> linarith
  subst r
  exact ⟨rfl,by linarith,by linarith⟩

theorem slice_bound (y x : I → ℝ) (r : I → ℕ) (q : I → Prop)
    (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ)) (he : P.error y F ≤ 1)
    (hk : 0 < (k:ℝ)) (ht : t < k) (hd : 0 ≤ d)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hb : l+u ≤ 1)
    (hx : ∀ i ∈ P.labels, r i < k ∧ 0 ≤ x i ∧ x i < 1 ∧ |y i-(r i+x i)/k| ≤ d)
    (hq : ∀ i ∈ P.labels, q i ↔ r i = t)
    (J : ℝ → Prop) (jin : ∀ v, l < v → v < l+u → J v)
    (jout : ∀ v, J v → l ≤ v ∧ v ≤ l+u) :
    |P.prob (fun i => q i ∧ J (x i)) - u/k| ≤
      u/k*P.error y F + 4*d + 7/R := by
  apply P.interval_bound y _ (a := (t+l)/k) hR hF he hd (by positivity)
    (by positivity) _ (fun i => (r i+x i)/k)
  · intro i hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hx i hi
    exact ⟨(box_bounds hk h₁ h₂ h₃).1,(box_bounds hk h₁ h₂ h₃).2,h₄⟩
  · intro i hi ha hc
    obtain ⟨_,h₁,h₂,_⟩ := hx i hi
    obtain ⟨ht',h₃,h₄⟩ := box_slice hk h₁ h₂ hl hb ha hc
    exact ⟨(hq i hi).mpr ht',jin _ h₃ h₄⟩
  · intro i hi hit
    obtain ⟨h₁,h₂⟩ := jout _ hit.2
    rw [(hq i hi).mp hit.1,← add_div,div_le_div_iff_of_pos_right hk,
      div_le_div_iff_of_pos_right hk]
    constructor <;> linarith
  rw [← add_div,div_le_one hk]
  have h : (t:ℝ)+1 ≤ k := by exact_mod_cast (show t+1 ≤ k from ht)
  linarith

end

end Collatz.Rees
