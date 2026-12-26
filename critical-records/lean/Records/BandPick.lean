module

public import Records.ShortPrefix

/-! The aggregate cost of all short prefixes is small. One bounded shift then carries a fixed fraction of the original mass. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {S n L r R : ℕ} {K b c y : ℝ}
open scoped Topology

def costs (K : ℝ) (n S L r : ℕ) :=
  prob slope (represented n L r K (margin L r) (S := S))

def tail (L : ℕ) (K y : ℝ) (R : ℕ) : Prop :=
  ∀ n S : ℕ, 0 < n → (n:ℝ)-S*slope ≤ y →
    ∀ s : Finset ℕ, (∀ r ∈ s, R ≤ r ∧ r ≤ S+extra L) →
      ∑ r ∈ s, costs K n S L r ≤ db S / 256

lemma tail_exists (L : ℕ) (K y : ℝ) : ∃ R, tail L K y R := by
  obtain ⟨g,hg⟩ := flexible (by norm_num : (0:ℝ)<1/4) decay_bounds.1 decay_bounds.2
  let q := decay*exp g.κ
  have hq : 0 < q := mul_pos decay_bounds.1 (exp_pos _)
  let F (r : ℕ) := ((r:ℝ)+4)^3*q^r
  have hc := tailC_pos g K y L
  obtain ⟨R,hR⟩ := ((tendsto_sum_nat_add (f := F)).eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/256/tailC g K y L))).exists
  refine ⟨R,?_⟩
  intro n S hn hy s hs
  have hd := decay_pos S
  have hu := (after_bound R F s (series_sum 3 hq.le hg)
    (fun r => by unfold F; positivity) fun _ h => (hs _ h).1).trans hR.le
  apply le_trans _ ((mul_le_mul_of_nonneg_left hu
    (show 0 ≤ tailC g K y L*db S by positivity)).trans _)
  · rw [mul_sum]
    apply sum_le_sum
    intro r hr
    simpa only [costs] using short_cost g hn (hs _ hr).2 hy K
  exact le_of_eq (by field_simp)

def fraction (K : ℝ) (L : ℕ) :=
  1/(256*codeC K L*series 1 decay)

lemma fraction_pos (K : ℝ) (L : ℕ) : 0 < fraction K L := by
  have := codeC_pos K L
  have hs := series_pos 1 decay_bounds.1 decay_bounds.2
  unfold fraction
  positivity

lemma near_cost (hl : 0 < L) (n S R : ℕ) (K : ℝ) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r ≤ R ∧ r ≤ S+extra L)
    (h : ∀ r ∈ s, prob slope (actual n (margin L R) (S := S+extra L-r)) ≤
      fraction K L*db S) :
    ∑ r ∈ s, costs K n S L r ≤ db S / 256 := by
  have hd := decay_pos S
  have hc := codeC_pos K L
  have ht := series_pos 1 decay_bounds.1 decay_bounds.2
  have hf := fraction_pos K L
  have hh := decay_bounds.1
  apply le_trans _ ((mul_le_mul_of_nonneg_left (series_le 1 decay_bounds.1.le decay_bounds.2 s)
    (show 0 ≤ codeC K L * (fraction K L*db S) by positivity)).trans _)
  · rw [mul_sum]
    apply sum_le_sum
    intro r hr
    have hp := prob_mono slope_bias (P := actual n (margin L r) (S := S+extra L-r))
      (R := actual n (margin L R)) (fun _ hx => shrink_actual hx (margin_anti hl (hs r hr).1))
    rw [costs]
    apply (represented_cost (hs r hr).2 n K).trans
    apply le_trans (mul_le_mul
      (show codeC K L*(r+1)*decay^r ≤ codeC K L*(r+4)*decay^r by gcongr; norm_num)
      (hp.trans (h r hr)) (prob_nonneg slope_bias _) (by positivity))
    exact le_of_eq (by ring)
  exact le_of_eq (by unfold fraction; field_simp)

theorem pick (hn : 0 < n) (hl : 0 < L) (hR : tail L K y R)
    (hy : (n:ℝ)-S*slope ≤ y)
    (h : db S/64 ≤ ∑ r ∈ range (S+extra L+1), costs K n S L r) :
    ∃ r ≤ R, r ≤ S+extra L ∧
      fraction K L*db S ≤ prob slope (actual n (margin L R) (S := S+extra L-r)) := by
  by_contra! hno
  let s := range (S+extra L+1)
  have h₁ := near_cost hl n S R K (s.filter fun r => r ≤ R) (by
    intro r hr
    exact ⟨(mem_filter.mp hr).2,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hr).1)⟩)
    fun r hr => (hno r (mem_filter.mp hr).2
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hr).1))).le
  have h₂ := hR n S hn hy (s.filter fun r => ¬r ≤ R) (by
    intro r hr
    exact ⟨le_of_not_ge (mem_filter.mp hr).2,Nat.le_of_lt_succ
      (mem_range.mp (mem_filter.mp hr).1)⟩)
  have hu := add_le_add h₁ h₂
  rw [sum_filter_add_sum_filter_not] at hu
  linarith only [h,hu,decay_pos S]

end Band

end
end Collatz.B2
