module

public import Weights.Reserve

/-! Adding a small linear term gives contraction at first passage, uniformly in both state variables. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Bridge (decay decay_pos)

def threshold := 1+2*fixed/(1-shrink)

lemma thresh_ge : 1 ≤ threshold :=
  le_add_of_nonneg_right (div_nonneg (mul_pos (by norm_num) fixed_pos).le
    (sub_pos.mpr shrink_bias.2).le)

structure Kernel where
  F : ℕ → ℝ → ℝ
  K : ℝ
  hK : 0 < K
  bounds : ∀ r x, pass r x → 1 ≤ F r x ∧ x ≤ F r x ∧ F r x ≤ K*x
  δ : ℝ
  hδ : Bias δ
  total : ∀ r x, pass r x → ∀ n, ∑ j ∈ range (n+1), stopped F r x j ≤ δ * F r x

namespace Barrier
variable (g : Barrier) {r n : ℕ} {x η T : ℝ}

lemma deficit (he : 0 < η) (ht : T = 4*fixed/η) (hx : 0 ≤ x) :
    4*fixed ≤ T*(if x ≤ threshold then η else 0) + 2*(1-shrink)*x := by
  have hp := sub_pos.mpr shrink_bias.2
  split
  · rw [ht,div_mul_cancel₀ _ he.ne']
    exact le_add_of_nonneg_right (by positivity)
  · rename_i hh
    have hu : 2*fixed/(1-shrink) < x :=
      (lt_add_of_pos_left _ one_pos).trans (lt_of_not_ge hh)
    rw [div_lt_iff₀ hp] at hu
    linarith only [hu]

lemma bound_sum (he : 0 < η) (hs : g.Saves threshold η)
    (ht : T = 4*fixed/η) (ha : pass r x) (n : ℕ) :
    ∑ j ∈ range (n+1), stopped (g.boost T) r x j ≤
      g.boost T r x - 2*(1-shrink)*x := by
  have ht' : 0 < T := ht.symm ▸ div_pos (mul_pos (by norm_num) fixed_pos) he
  have h₁ := mul_le_mul_of_nonneg_left (g.stopped_sum hs he ha n) ht'.le
  have h₂ := stopped_flow_sum ha.pos.le r n
  simp only [g.stopped_boost,sum_add_distrib,← mul_sum,boost]
  linarith only [h₁,h₂,deficit he ht ha.pos.le]

include g in
theorem toKernel : Nonempty Kernel := by
  obtain ⟨η,he,hs⟩ := g.save threshold thresh_ge
  let T := 4*fixed/η
  have ht : 0 < T := div_pos (mul_pos (by norm_num) fixed_pos) he
  let K := T*g.K+4
  have hk : 4 < K := lt_add_of_pos_left _ (mul_pos ht g.hK)
  have hk' : 0 < K := by linarith
  let δ := 1-2*(1-shrink)/K
  have hδ : Bias δ := by
    have hr := sub_pos.mpr shrink_bias.2
    refine ⟨sub_pos.mpr ((div_lt_one hk').mpr (by linarith only [shrink_bias.1,hk])),
      sub_lt_self _ (by positivity)⟩
  refine ⟨g.boost T,K,hk',fun _ _ h => g.boosted ht h,δ,hδ,?_⟩
  intro r x ha n
  apply (g.bound_sum he hs (show T = 4*fixed/η from rfl) ha n).trans
  unfold δ
  rw [sub_mul,one_mul]
  apply sub_le_sub_left
  have hr := sub_pos.mpr shrink_bias.2
  rw [div_mul_eq_mul_div,div_le_iff₀ hk',mul_assoc _ x]
  exact mul_le_mul_of_nonneg_left ((g.boosted ht ha).2.2.trans_eq (mul_comm K x)) (by positivity)

end Barrier

structure Renewal where
  F : ℕ → ℝ → ℝ
  K : ℝ
  hK : 0 < K
  bounds : ∀ r x, pass r x → 1 ≤ F r x ∧ x ≤ F r x ∧ F r x ≤ K*x
  M : ℕ
  δ : ℝ
  hδ : Bias δ
  convolution : ∀ r x, pass r x → ∀ n,
    ∑ j ∈ range (n+1), stopped F r x j * decay (n-j+M) ≤ δ * F r x * decay (n+M)

theorem Kernel.renewal (g : Kernel) : Nonempty Renewal := by
  obtain ⟨M,δ,hδ,hs⟩ := shift_weight g.hδ (mul_pos g.hK kernelCost_pos)
  refine ⟨g.F,g.K,g.hK,g.bounds,M,δ,hδ,?_⟩
  intro r x ha n
  have hf := fun r x (a : pass r x) => zero_le_one.trans (g.bounds r x a).1
  apply hs _ _ _ (hf r x ha) (stopped_nn hf _ _) (g.total r x ha n)
  intro j
  apply (stopped_mono (fun r x a => (g.bounds r x a).2.2) r x j).trans
  apply (mul_le_mul_of_nonneg_left (stopped_flow_le ha.floor r j) g.hK.le).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (g.bounds r x ha).2.1
    (mul_nonneg (mul_pos g.hK kernelCost_pos).le (decay_pos _).le)

theorem renewal_exists (c : Grid.Certificate) : Nonempty Renewal := by
  obtain ⟨g⟩ := barrier_exists c
  obtain ⟨k⟩ := g.toKernel
  exact k.renewal

end
end Collatz.Weights
