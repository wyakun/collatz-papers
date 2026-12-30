module

public import CollatzRank.StatePeriod

/-! A simultaneous dichotomy for both weighted tables
and the full state sequence. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

def bestRank (x : ℤ) (N : ℕ) := min (stateRank x N) (minTableRank x N)

theorem recurrence_central {a : ℕ → ℚ} {N d : ℕ}
    {v : Fin (d+1) → ℚ} (hv : v ≠ 0)
    (h : ∀ t < N-d, ∑ i, a (t+i.val) * v i = 0) : centralRank a N ≤ d := by
  have hwidth : centralRank a N ≤ (N-1)/2+1 := Matrix.rank_le_width _
  by_cases hd : (N-1)/2+1 ≤ d
  · exact hwidth.trans hd
  by_cases hn : N = 0
  · subst N
    exact (Matrix.rank_le_height _).trans (Nat.zero_le d)
  have hp : 0 < Module.finrank ℚ (relations a N d) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v,mem_relations.mpr h⟩,fun h' => hv (congrArg Subtype.val h')⟩
  have hw := wordRank_add_nullity a N d
  exact (wordRank_antitone_after a (by omega : wordRank a N d < d+1)
    (by omega : d ≤ (N-1)/2)).trans (by omega)

theorem period_rank {x : ℤ} {s p : ℕ} (hp : 0 < p) (h : PeriodFrom x s p)
    (N : ℕ) : bestRank x N ≤ s+p := by
  let a : Fin (s+p+1) := ⟨s,by omega⟩
  let b : Fin (s+p+1) := ⟨s+p,by omega⟩
  let v (i : Fin (s+p+1)) : ℚ := (if i = a then 1 else 0) - (if i = b then 1 else 0)
  have hab : a ≠ b := by
    intro he
    have hh : s = s+p := congrArg Fin.val he
    omega
  have hv : v ≠ 0 := fun he => by simpa [v,hab] using congrFun he a
  apply (min_le_left _ _).trans
  unfold stateRank
  apply recurrence_central hv
  intro t _
  simp only [v, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (orbit x (t+s):ℚ) - (orbit x (t+(s+p)):ℚ) = 0
  rw [add_comm t s,add_comm t (s+p),h t,sub_self]

theorem rank_period {x : ℤ} {N d : ℕ} (hx : 0 < x) (hr : bestRank x N ≤ d)
    (hN : quadLength d ≤ N) (he : (x+1)*5^d < 2^(N-d)) : OrbitPeriodic x := by
  have hw (o : Bool) (h : tableRank x o N ≤ d) : OrbitPeriodic x := by
    obtain ⟨s,p,hp,_,hs⟩ := weighted_period o hx h hN he
    exact ⟨s,p,hp,hs⟩
  unfold bestRank minTableRank at hr
  rcases min_le_iff.mp hr with h | h
  · apply state_period hx h hN
    have hl : (3:ℤ)^(d-1) ≤ 5^d :=
      (pow_le_pow_right₀ (by decide) (Nat.sub_le d 1)).trans
        (pow_le_pow_left₀ (by decide) (by decide) d)
    exact ((mul_le_mul_of_nonneg_left hl (by omega : 0 ≤ x+1)).trans_lt he).trans_le
      (pow_le_pow_right₀ (by decide) (Nat.le_succ _))
  · exact (min_le_iff.mp h).elim (hw false) (hw true)

theorem rank_threshold {x : ℤ} {N m : ℕ} (hx : 0 < x) (hm : x+1 < 2^m)
    (hmN : 2*m ≤ N) (hN : 128 ≤ N) (hn : ¬OrbitPeriodic x) :
    N < quadLength (bestRank x N) := by
  let d := bestRank x N
  by_contra! ht
  apply hn
  apply rank_period hx le_rfl ht
  have h₀ : d*(d+3)/2 ≤ N := ht
  have h₁ : 8*d ≤ N := by
    by_contra! h
    have hd : 16 < d := by omega
    nlinarith [show d*(d+3) < 2*N+2 by omega]
  have h₂ : (5:ℤ)^d ≤ 2^(3*d) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by decide) (by decide) _
  refine (mul_lt_mul_of_pos_right hm (by positivity : (0:ℤ) < 5^d)).trans_le ?_
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℤ) ≤ 2^m)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by decide) (show m+3*d ≤ N-d by omega)

end
end CollatzRank
