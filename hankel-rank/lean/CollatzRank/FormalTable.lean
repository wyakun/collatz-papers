module

public import CollatzRank.FormalBranch

/-! The scale is initialized at 1. The linear coordinate and its
quadratic branch equation are continued together before using the origin. -/

@[expose] public section
namespace CollatzRank
open Polynomial Submodule
noncomputable section

def tableBase (o : Bool) : ℚ := if o then 3 else 1
def tableChange (o : Bool) : ℚ := if o then -2 else 2/3
def tableUnit (o : Bool) : ℚ := if o then 1 else 3

def feeding (o : Bool) (b : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | i+1 => tableBase o * feeding o b i + tableChange o * b i

def FormalTable (o : Bool) (b : ℕ → ℚ) : Prop :=
  ∀ t, b t = 0 ∨ b t = tableUnit o * feeding o b t

theorem table_rule {q : ℚ[X]} (hq : q ≠ 0) {b : ℕ → ℚ} (hb : act q b = 0)
    {o : Bool} (h : ∀ t < quadLength q.natDegree,
      b t = 0 ∨ b t = tableUnit o * feeding o b t) : FormalTable o b := by
  let c := feeding o b
  let V := span ℚ (Set.range (firstTails b q.natDegree))
  obtain ⟨hbV,hV⟩ := shift_span hq hb
  have hc : forward ℚ c - tableBase o • c ∈ V := by
    have h' : forward ℚ c - tableBase o • c = tableChange o • b := by
      funext i
      change feeding o b (i+1) - tableBase o * feeding o b i = tableChange o * b i
      rw [feeding]
      ring
    rw [h']
    exact V.smul_mem _ hbV
  let W := quadSpan (firstTails b q.natDegree) c
  have hw := W.sub_mem (quad_prod c hbV hbV) (W.smul_mem (tableUnit o) (quad_c c hbV))
  have hz : b*b - tableUnit o • (c*b) = 0 := by
    apply quad_initial hV hc hw
    intro i hi
    change b i*b i - tableUnit o * (feeding o b i * b i) = 0
    rcases h i hi with he | he <;> rw [he] <;> ring
  intro i
  have he : b i*b i - tableUnit o * (feeding o b i*b i) = 0 := congrFun hz i
  have h' : b i*(b i-tableUnit o * feeding o b i) = 0 := by linear_combination he
  simpa only [mul_eq_zero,sub_eq_zero] using h'

theorem feeding_match {x : ℤ} {o : Bool} {L : ℕ} {b : ℕ → ℚ}
    (he : ∀ j < L, b j = (table x o j : ℚ)) :
    ∀ j ≤ L, feeding o b j = scale3 x j := by
  intro j hj
  induction j with
  | zero => simp [feeding, scale3, evenCount]
  | succ i ih =>
    rw [feeding, he i hj, ih (by omega), scale3_step]
    cases o <;> simp only [table, tableBase, tableChange, Bool.false_eq_true,
      ite_false, ite_true] <;> split <;> push_cast <;> ring

theorem table_formal {x : ℤ} {o : Bool} {d N : ℕ} (hr : tableRank x o N ≤ d)
    (hN : quadLength d ≤ N) (hd : d < N) :
    ∃ (P : ℤ[X]) (b : ℕ → ℚ), P.IsPrimitive ∧ LeastFilter b (ratPoly P) ∧
      P.natDegree ≤ d ∧ (∀ j < N-d+P.natDegree, b j = table x o j) ∧ FormalTable o b := by
  unfold tableRank at hr
  rw [show N = (N-1)+1 by omega] at hr
  obtain ⟨P,b,hP,hb,hk,hm⟩ := rank_extension (fun i => (table x o i:ℚ)) (by omega : d ≤ N-1) hr
  have he : ∀ j < N-d+P.natDegree, b j = table x o j := fun j hj => hm j (by omega)
  refine ⟨P,b,hP,hb,hk,he,table_rule hb.nonzero hb.kills ?_⟩
  rw [ratPoly_degree]
  intro t ht
  have hL := quadLength_add hk hN
  rw [he t (by omega), feeding_match he t (by omega)]
  cases o <;> by_cases ht : orbit x t % 2 = 0 <;> simp [table,tableUnit,ht]

end
end CollatzRank
