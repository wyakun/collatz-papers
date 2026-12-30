module

public import CollatzRank.ModelRank
public import Mathlib.Topology.Order.LiminfLimsup

/-! A quadratic obstruction for continuation with the weighted alphabet.
It concerns variable starts and both width and agreement length are explicit. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

/-- A finite range on which a recurrence agrees with a second sequence. -/
theorem restrict_relation {u v : ℕ → ℚ} {P : ℚ[X]} {L d : ℕ}
    (hn : P ≠ 0) (hk : P.natDegree ≤ d) (hu : act P u = 0) (he : ∀ i < L, v i = u i) :
    Relation v L d P := by
  refine ⟨hn,hk,?_⟩
  intro i hi
  have ht := congrFun hu i
  rw [act_range _ _ _ (Nat.lt_succ_of_le hk),Pi.zero_apply] at ht
  rw [act_range _ _ _ (Nat.lt_succ_of_le hk),← ht]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [he _ (by have := Finset.mem_range.mp hj; omega)]

/-- Competing one-sided continuations need not have the same annihilator.
Agreement through the sum of the orders already determines the whole sequence. -/
theorem agree_recurrences {u v : ℕ → ℚ} {P Q : ℚ[X]} {L : ℕ}
    (hp : P ≠ 0) (hq : Q ≠ 0) (hu : act P u = 0) (hv : act Q v = 0)
    (hl : P.natDegree + Q.natDegree ≤ L) (he : ∀ i < L, u i = v i) : u = v := by
  apply sub_eq_zero.mp
  apply act_unique (mul_ne_zero hp hq)
  · rw [map_sub]
    have h₁ : act (P*Q) u = 0 := by rw [mul_comm,act_mul,hu,map_zero]
    rw [h₁,act_mul,hv,map_zero,sub_zero]
  · rw [natDegree_mul hp hq]
    intro t ht
    exact sub_eq_zero.mpr (he t (by omega))

/-- Every continuation of order at most k has the same values as u if
it has at least 2k initial entries in common with u. A change in the
next entry therefore raises the central rank from k to k+1. -/
theorem rank_jump {u v : ℕ → ℚ} {P : ℚ[X]} {k L : ℕ} (hp : LeastFilter u P)
    (hk : P.natDegree = k) (hl : 2*k ≤ L) (he : ∀ i < L, v i = u i) (hn : v L ≠ u L) :
    (∀ j, 2*k ≤ j → j ≤ L → centralRank v j = k) ∧ centralRank v (L+1) = k+1 := by
  have lower (j : ℕ) (hj : 2*k ≤ j) {d : ℕ} {Q : ℚ[X]} (hd : d ≤ k)
      (hq : Relation v j d Q) :
      k ≤ Q.natDegree ∧ ∀ i < j-d+Q.natDegree, v i = u i := by
    obtain ⟨w,hw,hm⟩ := extend_window hq.1 v _ hq.2.2
    have hw' : w = u := by
      refine agree_recurrences hq.1 hp.nonzero hw hp.kills (L := Q.natDegree+k)
        (by omega) ?_
      intro i hi
      have := hq.2.1
      exact (hm _ (by omega)).trans (he _ (by omega))
    rw [hw'] at hw hm
    exact ⟨hk ▸ natDegree_le_of_dvd (hp.divides _ hw) hq.1,fun i hi => (hm i hi).symm⟩
  constructor
  · intro j hj hj'
    refine (restrict_relation (v := v) hp.nonzero hk.le hp.kills (L := j)
      (fun _ hi => he _ (hi.trans_le hj'))).rank.antisymm ?_
    by_contra! hs
    obtain ⟨Q,hQ⟩ := (rank_iff_relation (u := v)
      (show centralRank v j < j by omega)).mp le_rfl
    exact (not_le_of_gt hs) ((lower j hj hs.le hQ).1.trans hQ.2.1)
  · have ha := restrict_relation hp.nonzero hk.le hp.kills he
    have hb : Relation v (L+1) (k+1) P := ⟨hp.nonzero,by omega,by
      rw [Nat.add_sub_add_right]; exact ha.2.2⟩
    refine hb.rank.antisymm ?_
    by_contra! hs
    obtain ⟨Q,hQ⟩ := (rank_iff_relation (u := v) (show k < L+1 by omega)).mp (by omega)
    obtain ⟨hd,hv⟩ := lower (L+1) (by omega) le_rfl hQ
    exact hn (hv _ (by omega))

theorem matched_kernel {u v : ℕ → ℚ} {P Q : ℚ[X]} {d L : ℕ}
    (hp : LeastFilter u P) (hm : P.Monic) (hk : P.natDegree = d) (hl : 2*d ≤ L)
    (he : ∀ i < L, v i = u i) (hQ : Relation v L d Q) (hmQ : Q.Monic) :
    Q = P := by
  have hd : P ∣ Q := by
    apply (hp.permanent (show d+P.natDegree ≤ L by omega) Q).mp
    intro i hi
    rw [← hQ.2.2 i hi,act_range _ _ _ (Nat.lt_succ_of_le hQ.2.1),
      act_range Q v i (Nat.lt_succ_of_le hQ.2.1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he _ (by have := Finset.mem_range.mp hj; omega)]
  have hh := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hm hd (hQ.2.1.trans hk.ge)
  rwa [hmQ.leadingCoeff,map_one,mul_one] at hh

namespace Blocks

theorem quadratic_barrier (p : ℕ) (hp : 4 ≤ p) :
    let d := 4*p
    let L := 2*blocks p
    8*L+16 = d*(d+4) ∧ 2*d ≤ L ∧
      ∃ R : ℚ[X], R.Monic ∧ R.natDegree = d ∧ common * R = cyclePoly p * cyclePoly (p+1) ∧
        ∃ x : ℤ, 0 < x ∧ (∀ i < L, (table x true i:ℚ) = model p i) ∧
          Relation (fun i => (table x true i:ℚ)) L d R ∧
          (∀ Q, Relation (fun i => (table x true i:ℚ)) L d Q → Q.Monic → Q = R) ∧
          (∀ j, 2*d ≤ j → j ≤ L → tableRank x true j = d) ∧
          tableRank x true (L+1) = d+1 ∧
          ∀ Q : ℚ[X], Q ≠ 0 → Q.natDegree ≤ d →
            act Q (fun i => (table x true i:ℚ)) ≠ 0 := by
  let d := 4*p
  let L := 2*blocks p
  have h₀ : 0 < p := by omega
  have hL : L + 2 = 2*(p*(p+1)) := by
    dsimp [L,blocks]
    rw [show (2:ℕ)*(p*(p+1)-1)+2 = 2*((p*(p+1)-1)+1) by ring,
      Nat.sub_add_cancel (Nat.mul_pos h₀ (Nat.succ_pos _))]
  have h₂ : 2*d ≤ L := by dsimp [d]; nlinarith [Nat.mul_le_mul_right p hp]
  obtain ⟨R,hm,he,hc,hR⟩ := model_least h₀
  obtain ⟨x,hx,hh⟩ := realize_model p
  obtain ⟨hs,hj⟩ := rank_jump hR he h₂ hh (fails_next x h₀)
  refine ⟨?_,h₂,R,hm,he,hc,x,hx,hh,restrict_relation hm.ne_zero he.le hR.kills hh,
    fun _ => matched_kernel hR hm he h₂ hh,hs,hj,?_⟩
  · change 8*L+16 = d*(d+4)
    dsimp [d]
    nlinarith
  · intro Q hq hk hkill
    have hb : Relation (fun i => (table x true i:ℚ)) (L+1) d Q :=
      ⟨hq,hk,by simp [hkill]⟩
    exact Nat.not_succ_le_self d (le_trans hj.ge hb.rank)

open Filter Topology in
/-- A subquadratic length threshold fails for arbitrarily large ranks.
No simultaneous bound on the starting integer is imposed. -/
theorem no_short_threshold (f : ℕ → ℕ)
    (hf : Tendsto (fun d => (f d:ℝ) / (d:ℝ)^2) atTop (𝓝 0)) (D : ℕ) :
    ∃ (x : ℤ) (d L : ℕ), 0 < x ∧ D ≤ d ∧ 2*d ≤ L ∧ f d ≤ L ∧
      tableRank x true L = d ∧ tableRank x true (L+1) = d+1 := by
  have he : ∀ᶠ d : ℕ in atTop, (f d:ℝ) / (d:ℝ)^2 < 1/8 :=
    hf.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  let s := n+D+4
  let d := 4*s
  let L := 2 * blocks s
  have hd : 16 ≤ d := by dsimp [d,s]; omega
  have hu := (div_lt_iff₀ (by positivity : (0:ℝ) < (d:ℝ)^2)).mp
    (hn d (by dsimp [d,s]; omega))
  have hsmall : 8*f d < d^2 := by
    exact_mod_cast (show 8*(f d:ℝ) < (d:ℝ)^2 by linarith)
  obtain ⟨hL,h₂,_,_,_,_,x,hx,_,_,_,hp,hj,_⟩ := quadratic_barrier s (by dsimp [s]; omega)
  change 8*L+16 = d*(d+4) at hL
  exact ⟨x,d,L,hx,by dsimp [d,s]; omega,h₂,by nlinarith,hp L h₂ le_rfl,hj⟩

end Blocks
end
end CollatzRank
