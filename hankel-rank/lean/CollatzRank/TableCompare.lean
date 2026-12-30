module

public import CollatzRank.Recovery

/-! Adjacent shift relations compare the two finite words with a single
word made from the accumulated powers of three. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

def powerWord (x : ℤ) (i : ℕ) : ℚ := scale3 x i

def mode (o : Bool) : ℚ[X] := X - C (tableBase o)

theorem tableChange_ne (o : Bool) : tableChange o ≠ 0 := by
  cases o <;> norm_num [tableChange]

theorem mode_step (o : Bool) (y : ℕ → ℚ) (i : ℕ) :
    act (mode o) y i = y (i+1) - tableBase o * y i := by
  have he := act_period 0 1 (tableBase o) y i
  simpa only [pow_zero,one_mul,pow_one,zero_add,Nat.add_comm 1 i,mode] using he

theorem mode_word (x : ℤ) (o : Bool) :
    act (mode o) (powerWord x) =
      tableChange o • (fun i => (table x o i:ℚ)) := by
  let w (i : ℕ) : ℚ := table x o i
  have hf (i : ℕ) : powerWord x i = feeding o w i :=
    (feeding_match (x := x) (o := o) (b := w) (L := i) (fun _ _ => rfl) i le_rfl).symm
  funext i
  rw [mode_step,hf,hf,feeding,Pi.smul_apply,smul_eq_mul]
  dsimp [w]
  ring

theorem mode_filter (x : ℤ) (o : Bool) (Q : ℚ[X]) :
    act (mode o * Q) (powerWord x) =
      tableChange o • act Q (fun i => (table x o i:ℚ)) := by
  rw [mul_comm,act_mul,mode_word,map_smul]

theorem relation_at_rank (v : ℕ → ℚ) (L : ℕ) :
    ∃ Q, Relation v L (centralRank v L) Q := by
  by_cases h : centralRank v L < L
  · exact (rank_iff_relation h).mp le_rfl
  · exact ⟨1,one_ne_zero,by simp,fun _ hi => by omega⟩

theorem compare_tables (x : ℤ) (N : ℕ) (o : Bool) :
    tableRank x o N ≤ centralRank (powerWord x) (N+1) ∧
    centralRank (powerWord x) (N+1) ≤ tableRank x o N + 1 := by
  constructor
  · obtain ⟨Q,hn,hd,he⟩ := relation_at_rank (powerWord x) (N+1)
    apply Relation.rank (P := Q)
    refine ⟨hn,hd,fun i hi => ?_⟩
    change i < N-centralRank (powerWord x) (N+1) at hi
    have hh := congrFun (mode_filter x o Q) i
    rw [act_mul,mode_step,he _ (by omega),he _ (by omega),mul_zero,sub_zero,
      Pi.smul_apply,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (tableChange_ne _)
  · obtain ⟨Q,hn,hd,he⟩ := relation_at_rank (fun i => (table x o i:ℚ)) N
    have hm : (mode o).Monic := monic_X_sub_C _
    apply Relation.rank (P := mode o * Q)
    refine ⟨mul_ne_zero hm.ne_zero hn,?_,fun i hi => ?_⟩
    · rw [natDegree_mul hm.ne_zero hn,mode,natDegree_X_sub_C,add_comm]
      exact Nat.add_le_add_right hd 1
    · rw [Nat.add_sub_add_right] at hi
      rw [mode_filter,Pi.smul_apply,smul_eq_mul,he _ hi,mul_zero]

end
end CollatzRank
