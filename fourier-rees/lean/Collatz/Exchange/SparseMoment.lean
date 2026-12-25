module

public import Collatz.Exchange.SparseRecords

/-!
# The sparse segment moment with constants independent of the density
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Precision Fourier

variable {s r h e D b : ℕ} {p v a γ β A C : ℝ} {x : Bits (2*D)}

lemma interval_price (hp : 0 < p) (ha : 0 < a) (hr : 1 ≤ (r:ℝ))
    (hb : 300*(12+A) ≤ ((r:ℝ)-1)*a) :
    12+A ≤ (copies p:ℝ)*(((r:ℝ)-1)*(a*p)) := by
  have he := mul_le_mul_of_nonneg_left (copies_lower hp)
    (mul_nonneg (sub_nonneg.mpr hr) ha.le)
  linarith only [he,hb]

theorem sparse_sum (g : Range p v s r D h e) (hp : p ≤ 1/2000)
    (hx : Admissible p D b x) (hA : 0 ≤ A) (ha : 0 < a) (hr : 1 ≤ (r:ℝ))
    (hb : 300*(12+A) ≤ ((r:ℝ)-1)*a) :
    ∑ k ∈ band (cutoff v s), exp (-((r:ℝ)-1)*sparseCost a p h e D b k x) ≤
      (σ r*s)^(-A)*2 := by
  let t := fun k => decision (b+h) e k x
  let L := length p D
  have hl := copies_fit g hp
  have hs := short x (b+h) e (by omega : 2*(D/3) ≤ 2*D)
  have hc (j : ℕ) (hj : j ∈ range (copies p)) := by
    have hu : j*L+L ≤ D/3 := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ (mem_range.mp hj)).trans hl
    exact RunCost.shifted_record hs hu (by norm_num [δ] : δ < 1/18)
      (adequate g hp hx (mem_range.mp hj)) le_rfl
  have h₁ : 0 < σ r*s := by linarith [g.scale]
  have ht := interval_price g.bias.1 ha hr hb
  have he := Moment.many_blocks (μ := 12) (C := 1) (A := A)
    (b := ((r:ℝ)-1)*(a*p)) (L := 2)
    (range (copies p)) (nonempty_range_iff.mpr (copies_pos _).ne') (band (cutoff v s))
    (fun k => RunCost.cost (t k) (D/3))
    (fun j k => RunCost.cost (RunCost.shift (t k) (j*L)) L)
    h₁ hA (mul_nonneg (sub_nonneg.mpr hr) (mul_pos ha g.bias.1).le)
    (by simpa only [one_mul,card_range] using ht) (fun k _ => RunCost.budget (t k) hl)
    (fun j hj k hk => ⟨RunCost.nonneg _ _,by
      rw [one_mul]
      exact (log_le_log h₁ (length_paid g)).trans ((hc j hj).1 k hk)⟩)
    (fun j hj => (hc j hj).2)
  apply le_trans _ he
  apply le_of_eq
  apply sum_congr rfl
  intro k _
  simp only [sparseCost,t,neg_mul,mul_assoc]

theorem sparse_moment (g : Range p v s r D h e) (hp : p ≤ 1/2000)
    (hA : 0 ≤ A) (ha : 0 < a) (hr : 1 ≤ (r:ℝ))
    (hb : 300*(12+A) ≤ ((r:ℝ)-1)*a) (hC : 0 ≤ C)
    (hγ : 0 < γ) (hg : Conditioning.gate p (β*p) γ ≤ 1)
    (hd : Discount p (β*p) h e D b (sparseCost a p h e D b) C) :
    MomentBound p γ r h e D b (band (cutoff v s))
      (((1+C)/2)^((r:ℝ)-1)*((σ r*s)^(-A)*2)) := by
  have h₁ : 0 < σ r*s := by linarith [g.scale]
  exact segment_bound g.bias hγ hg hC (by positivity) hr hd fun _ hx =>
    sparse_sum g hp hx hA ha hr hb

end

end Collatz.Exchange
