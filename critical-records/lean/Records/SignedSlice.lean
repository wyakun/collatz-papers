module

public import Records.WordSamples

/-! The one-block law against any bounded signed function of an observation. The cost uses the mean of the errors on observed fibres. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Groups
open Rees Exchange Exchange.FreeWord Matching Matching.Fibres Conditioning Fourier Fourier.Ordered
open GapLaw (radius radius_pos loss)

variable {m l d s p : ℕ} {i : Cut} {cs : List Cut} {J : MatchingAt} {v B δ : ℝ}

lemma signed_mean {g : Word → Observation} (hs : s ≤ d)
    (f : Observation → ℝ) (hf : ∀ t, |f t| ≤ 1) (T : Word → Prop) {w : ℝ} (hw : 0 ≤ w)
    (e : Cell (s+1) (d+1) g → ℝ) (hm : (∑ t, mass g t * e t) ≤ δ)
    (ht : ∀ t, |(law g t).prob T - w| ≤ w*e t) :
    let μ := sample (Nat.succ_pos s) (Nat.succ_le_succ hs)
    |μ.mean (fun W => if T W then f (g W) else 0) - w*μ.mean (fun W => f (g W))| ≤ w*δ := by
  dsimp only
  rw [← average (Nat.succ_pos s) (Nat.succ_le_succ hs) g,
    ← average (Nat.succ_pos s) (Nat.succ_le_succ hs) g,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hw)
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  have hh (W : Word) (hW : W ∈ (law g t).labels) : g W = t.val := (mem_filter.mp hW).2
  have h₁ : (law g t).mean (fun W => if T W then f (g W) else 0) =
      f t.val * (law g t).prob T := by
    rw [Sample.prob,← mean_scale]
    apply sum_congr rfl
    intro W hW
    simp [hh W hW,mul_ite]
  have h₂ : (law g t).mean (fun W => f (g W)) = f t.val := by
    conv_rhs => rw [← (law g t).mean_const (f t.val)]
    apply sum_congr rfl
    intro W hW
    simp only [hh W hW]
  rw [h₁,h₂,mul_left_comm w,← mul_sub,mul_comm w (f _),← mul_sub,abs_mul,
    abs_of_nonneg (mass_nonneg g t),mul_left_comm w,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg g t)
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (ht _)

def knows (J : MatchingAt) (f : Bits d → ℝ) :=
  ∀ x y, count x = count y → tag J x = tag J y → f x = f y

lemma represent (u : Bits d) (f : Bits d → ℝ) (hf : knows J f) (hu : ∀ x, |f x| ≤ 1) :
    ∃ F : Observation → ℝ, (∀ t, |F t| ≤ 1) ∧
      ∀ y : Bits d, count y = count u → f y = F (observed (J d (count u)) (pad y)) := by
  let R (t : Observation) (x : Bits d) := count x = count u ∧ tag J x = t
  let F t := if h : ∃ x, R t x then f h.choose else 0
  refine ⟨F,fun t => ?_,fun y hy => ?_⟩
  · unfold F
    split
    · exact hu _
    norm_num
  have he : ∃ x, R (observed (J d (count u)) (pad y)) x := ⟨y,hy,by rw [tag,hy]⟩
  unfold F
  rw [dite_eq_left he]
  exact hf _ _ (hy.trans he.choose_spec.1.symm) (by rw [he.choose_spec.2,tag,hy])

theorem signed_slice (hF : FibreAt J B v δ d) (u : Bits d) (hc : central d (count u))
    (h p : ℕ) (hh : (h:ℝ) ≤ B*d) (hp : (p:ℝ) ≤ B*d)
    (o : Sides) (i : Cut) (hl : 1/radius v d ≤ i.width) (hu : i.width ≤ 1)
    (z : ℝ) (f : Bits d → ℝ) (hf : knows J f) (hf' : ∀ x, |f x| ≤ 1) :
    let T (W : Word) := o.inside i (Sample.rotate ((localWord d W).X (count u) h p) z)
    |(slice u).mean (fun y => if T (pad y) then f y else 0) -
      i.width*(slice u).mean f| ≤ i.width*δ := by
  intro T
  let g := observed (J d (count u))
  obtain ⟨F,hF',hrep⟩ := represent u f hf hf'
  obtain ⟨_,e,_,hm,ht⟩ := (hF _ (count_le u) hc).2 h p hh hp
  have hw := (one_div_pos.mpr (radius_pos v d)).le.trans hl
  have hc' : ∀ t, |(law g t).prob T-i.width| ≤ i.width*e t := by
    intro t
    have hx := ht t (fun W => (localWord d W).X (count u) h p) (by
      intro W _
      rw [sub_self,abs_zero]
      positivity)
    apply hx.2 0 i.width z le_rfl hl (by simpa using hu)
    · intro W _ ha hb
      exact o.inner i _ ha (by simpa using hb)
    intro W _ hW
    exact ⟨(Sample.rotate_bounds _ _).1,by simpa using o.outer i _ hW⟩
  have hr := signed_mean (count_le u) F hF' T hw e hm hc'
  dsimp only at hr
  rw [← pad_average (count_le u),← pad_average (count_le u),← slice_mean,← slice_mean] at hr
  convert hr using 3
  · apply sum_congr rfl
    intro y hy
    simp only [hrep y (mem_filter.mp hy).2]
  congr 1
  apply sum_congr rfl
  intro y hy
  simp only [hrep y (mem_filter.mp hy).2]

end Groups

end
end Collatz.B2
