module

public import Records.Concrete

/-! The first uncharged witness must be late, outside the finite box, or deficient both in mismatches and in count excess. All alternatives refer to the actual shortest-veto construction. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Function
variable {n m p J b R g₀ l d S k D X Z : ℕ} {t ε q B U : ℝ} {cs : List Cut}

lemma gap_position (X S i : ℕ) (h : i < oddCount X S) :
    ∃ j < S, oddCount X j = i ∧ T^[j] X % 2 = 1 := by
  induction S with
  | zero => simp at h
  | succ S ih =>
    rw [oddCount] at h
    by_cases ht : i < oddCount X S
    · obtain ⟨j,hj,he,ho⟩ := ih ht
      exact ⟨j,by omega,he,ho⟩
    exact ⟨S,by omega,by omega,by omega⟩

def leftTime (S j D : ℕ) := 1 + (S - (j+D))
def rightTime (S j D : ℕ) := 1 + (j+D - S)

lemma aligned_times (S j D : ℕ) :
    j + leftTime S j D + D = S + rightTime S j D := by
  unfold leftTime rightTime
  omega

def pending (l b R g₀ : ℕ) (q : ℝ) (x : Bits S) (X Z j D : ℕ) :=
  let a := leftTime S j D
  let e := rightTime S j D
  let r := l - (j+a)
  l < j+a ∨ b < a+e ∨ (R:ℤ) < |initialDifference (T^[j] X) Z a e| ∨
    ((initial (T^[j] X) Z a e).hits (ending r (front l x)) < q ∧
     count (front l x) < oddCount X j + oddCount Z (e+r) + g₀)

def leftover (l n m b R g₀ : ℕ) (t ε q : ℝ) (x : Bits S) :=
  ∃ X Z k D j, witness n m t ε x X Z k D ∧ j < S ∧
    oddCount X j + k = n ∧ T^[j] X % 2 = 1 ∧ pending l b R g₀ q x X Z j D

lemma excluded_witness {x : Bits (l+d)} (hw : witness n m t ε x X Z k D)
    (hc : count x = n)
    (h : ¬joinPred (competing n b R g₀ q (l := l) (d := d)) x) :
    leftover l n m b R g₀ t ε q x := by
  have hcopy := hw
  obtain ⟨hX,hk,hkn,he,hd,_⟩ := hcopy
  have hc' : oddCount X (l+d) = n := by rw [← count_bits,hX.1,hc]
  obtain ⟨j,hj,hjk,ho⟩ := gap_position X (l+d) (n-k) (by omega)
  refine ⟨X,Z,k,D,j,hw,hj,by omega,ho,?_⟩
  let a := leftTime (l+d) j D
  let e := rightTime (l+d) j D
  let r := l - (j+a)
  change l < j+a ∨ b < a+e ∨ (R:ℤ) < |initialDifference (T^[j] X) Z a e| ∨ _
  by_cases ht : l < j+a
  · exact Or.inl ht
  by_cases hu : b < a+e
  · exact Or.inr (Or.inl hu)
  by_cases hv : (R:ℤ) < |initialDifference (T^[j] X) Z a e|
  · exact Or.inr (Or.inr (Or.inl hv))
  right; right; right
  have h₁ : j+a+r=l := by unfold r; omega
  have h₂ : e+r+d=D := by
    have ha : j+a+D=l+d+e := aligned_times _ _ _
    omega
  have heq := hX.1
  rw [append_bits] at heq
  rw [← heq,joinPred_apply] at h
  rw [← heq,front_append]
  by_contra! hn
  apply h
  refine ⟨X,Z,j,a,e,r,h₁,le_of_not_gt hu,le_of_not_gt hv,rfl,rfl,?_,?_,?_⟩
  · rw [h₂,he]
  · rw [h₂,hd]; omega
  exact or_iff_not_imp_left.mpr (fun h' => hn (lt_of_not_ge h'))

theorem balance_cover (g : Layout (l+d) cs) (M : MatchingAt)
    (hn : 0 < n) (ht : 0 ≤ t) (he : 0 < ε)
    {x : Bits (l+d)}
    (hx : balance g M n b R g₀ q (actual n t) (screen n p m J t B U ε) x) :
    ¬g.regular x ∨ (proxy g M n p m J t B U ε x ∧ ¬actual n t x ∧
      leftover l n m b R g₀ t ε q x) := by
  rcases hx with h|⟨hc,hf,hu⟩
  · exact .inl h
  obtain ⟨X,Z,k,D,hw⟩ := false_positive hn ht he hc hf
  exact .inr ⟨hc,hf,excluded_witness hw hc.2.1 hu⟩

end
end Collatz.B2
