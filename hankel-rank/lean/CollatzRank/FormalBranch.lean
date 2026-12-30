module

public import CollatzRank.QuadSpan
public import CollatzRank.SourceFilter
public import CollatzRank.RankHeight

/-!
The finite extension stage for the two return theorems. Branch bits in the extension
are formal choices. Identifying them with parity needs a separate argument.
-/

@[expose] public section
namespace CollatzRank
open Polynomial Submodule
noncomputable section

def stateRank (x : ℤ) (N : ℕ) : ℕ :=
  centralRank (fun t => (orbit x t:ℚ)) (N+1)

def FormalState (y : ℕ → ℚ) : Prop :=
  ∀ t, 2*y (t+1) = y t ∨ 2*y (t+1) = 3*y t+1

theorem state_rule {q : ℚ[X]} (hq : q ≠ 0) {y : ℕ → ℚ} (hy : act q y = 0)
    (h : ∀ t < quadLength q.natDegree,
      2*y (t+1) = y t ∨ 2*y (t+1) = 3*y t+1) : FormalState y := by
  let V := span ℚ (Set.range (firstTails y q.natDegree))
  obtain ⟨hyV,hV⟩ := shift_span hq hy
  have h₁ : forward ℚ 1 - (1:ℚ) • (1 : ℕ → ℚ) ∈ V := by
    rw [one_smul,show forward ℚ 1 = 1 from rfl, sub_self]; exact V.zero_mem
  let u := (2:ℚ) • forward ℚ y - y
  let v := (2:ℚ) • forward ℚ y - (3:ℚ) • y
  have hu : u ∈ V := V.sub_mem (V.smul_mem _ (hV hyV)) hyV
  have hv : v ∈ V := V.sub_mem (V.smul_mem _ (hV hyV)) (V.smul_mem _ hyV)
  have hw := (quadSpan (firstTails y q.natDegree) 1).sub_mem (quad_prod (1 : ℕ → ℚ) hu hv) (quad_c 1 hu)
  have hz : u*v-1*u = 0 := by
    apply quad_initial hV h₁ hw
    intro t ht
    change (2*y (t+1)-y t)*(2*y (t+1)-3*y t)-1*(2*y (t+1)-y t) = 0
    rcases h t ht with he | he <;> rw [he] <;> ring
  intro t
  have he : (2*y (t+1)-y t)*(2*y (t+1)-3*y t)-1*(2*y (t+1)-y t) = 0 :=
    congrFun hz t
  have hz' : (2*y (t+1)-y t)*(2*y (t+1)-(3*y t+1)) = 0 := by linear_combination he
  simpa only [mul_eq_zero, sub_eq_zero] using hz'

theorem quad_le {d N : ℕ} (hN : quadLength d ≤ N) : d ≤ N := by
  unfold quadLength at hN
  rw [show d*(d+3) = d*d+3*d by ring] at hN
  omega

theorem state_formal {x : ℤ} {d N : ℕ} (hr : stateRank x N ≤ d)
    (hN : quadLength d ≤ N) :
    ∃ (P : ℤ[X]) (y : ℕ → ℚ), P.IsPrimitive ∧ LeastFilter y (ratPoly P) ∧
      P.natDegree ≤ d ∧ (∀ j ≤ N-d+P.natDegree, y j = orbit x j) ∧ FormalState y := by
  obtain ⟨P,y,hP,hy,hk,he⟩ := rank_extension (fun i => (orbit x i:ℚ)) (quad_le hN) hr
  refine ⟨P,y,hP,hy,hk,he,state_rule hy.nonzero hy.kills ?_⟩
  rw [ratPoly_degree]
  intro t ht
  have hL := quadLength_add hk hN
  rw [he t (by omega),he (t+1) (by omega)]
  have h : 2*orbit x (t+1) = orbit x t ∨ 2*orbit x (t+1) = 3*orbit x t+1 := by
    rw [orbit]; split <;> omega
  exact_mod_cast h

end
end CollatzRank
