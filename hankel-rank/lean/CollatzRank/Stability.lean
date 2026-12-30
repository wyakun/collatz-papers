module

public import CollatzRank.QuadraticRank

/-! Exact finite rank and permanence of all relations in range. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {u : ℕ → ℚ} {L d : ℕ} {P : ℚ[X]}

/-- Width is declared separately from the polynomial degree. -/
def Relation (u : ℕ → ℚ) (L d : ℕ) (P : ℚ[X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ d ∧ ∀ i < L-d, act P u i = 0

theorem Relation.rank (h : Relation u L d P) : centralRank u L ≤ d := by
  let v (i : Fin (d+1)) := P.coeff i.val
  have hv : v ≠ 0 := by
    intro he
    have hh : P.leadingCoeff = 0 := congrFun he ⟨P.natDegree,Nat.lt_succ_of_le h.2.1⟩
    exact leadingCoeff_ne_zero.mpr h.1 hh
  apply recurrence_central hv
  intro t ht
  have he := h.2.2 t ht
  rw [act_range _ _ _ (Nat.lt_succ_of_le h.2.1),
    ← Fin.sum_univ_eq_sum_range (fun j => P.coeff j * u (t+j))] at he
  simpa only [v, mul_comm] using he

theorem rank_iff_relation (hd : d < L) :
    centralRank u L ≤ d ↔ ∃ Q, Relation u L d Q := by
  refine ⟨fun hr => ?_,fun ⟨_,h⟩ => h.rank⟩
  have hdim := wordRank_add_nullity u L d
  have hw := (wordRank_le_central u hd).trans hr
  have hpos : 0 < Module.finrank ℚ (relations u L d) := by omega
  obtain ⟨c,hc⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hn : ofFn (d+1) c.val ≠ 0 := by
    intro he
    exact hc (Subtype.ext (injective_ofFn _ (he.trans (ofFn_zero _).symm)))
  refine ⟨_,hn,Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _),?_⟩
  intro t ht
  rw [act_ofFn]
  simpa only [mul_comm] using mem_relations.mp c.property t ht

theorem LeastFilter.permanent (hp : LeastFilter u P) (hl : d+P.natDegree ≤ L)
    (Q : ℚ[X]) :
    (∀ i < L-d, act Q u i = 0) ↔ P ∣ Q := by
  constructor
  · intro h
    apply hp.divides
    apply act_unique hp.nonzero
    · rw [← act_mul,mul_comm,act_mul,hp.kills,map_zero]
    · exact fun i hi => h i (by omega)
  · rintro ⟨R,rfl⟩ i _
    rw [mul_comm,act_mul,hp.kills,map_zero,Pi.zero_apply]

theorem LeastFilter.rank_le (hp : LeastFilter u P) (L : ℕ) :
    centralRank u L ≤ P.natDegree :=
  Relation.rank (P := P) ⟨hp.nonzero,le_rfl,by simp [hp.kills]⟩

theorem LeastFilter.rank_eq (hp : LeastFilter u P) (hl : 2*P.natDegree ≤ L) :
    centralRank u L = P.natDegree := by
  refine (hp.rank_le L).antisymm ?_
  by_contra! hr
  obtain ⟨Q,hQ⟩ := (rank_iff_relation (u := u)
    (show centralRank u L < L by omega)).mp le_rfl
  have hdiv := (hp.permanent (show centralRank u L + P.natDegree ≤ L by omega) Q).mp hQ.2.2
  exact (not_le_of_gt hr) ((natDegree_le_of_dvd hdiv hQ.1).trans hQ.2.1)

theorem quad_twice (d : ℕ) : 2*d ≤ quadLength d := by
  unfold quadLength
  have hu : 4*d ≤ d*(d+3) := by nlinarith [Nat.le_mul_self d]
  omega

end
end CollatzRank
