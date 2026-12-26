module

public import Records.SelectionBound
public import Records.Stopping
public import Records.Coding

/-! Record tests on actual input words. The boundary is scaled by the gain to avoid division. Orbit closure imposes the lower barriers simultaneously on every representative. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Function Real Rees
variable {l d n m p J S : ℕ} {cs : List Cut} {t B U ε : ℝ}

def gain (x : Bits S) := 3^(count x)/(2:ℝ)^S

lemma gain_pos (x : Bits S) : 0 < gain x := by unfold gain; positivity

def reads (x : Bits S) (X : ℕ) :=
  bits X S = x ∧ Path X (T^[S] X) (count x) (gain x) (flow 0 x S)

def actual (n : ℕ) (t : ℝ) (x : Bits S) :=
  count x = n ∧ ∃ X, reads x X ∧ Record n (T^[S] X) (gain x) (flow 0 x S) t

def boundary (m : ℕ) (x : Bits S) :=
  ∑ i ∈ range S, if ones x i < m ∨ count x - m ≤ ones x i then term x S i else 0

lemma boundary_le (m : ℕ) (x : Bits S) : boundary m x ≤ flow 0 x S := by
  rw [flow_expansion x le_rfl,mul_zero,zero_add]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact mul_nonneg (div_nonneg (input_bounds x i).1 (by norm_num)) (exp_pos _).le

def reserves (p m : ℕ) (x : Bits S) :=
  p ≤ S ∧ m+1 ≤ ones x p ∧ m ≤ count (ending p x)

def barriers (m J : ℕ) (B U : ℝ) (x : Bits S) :=
  ∀ i ≤ S, (i = S ∨ input x i = 1) →
    -B ≤ walk x i ∧ (J ≤ ones x i → ones x i ≤ count x - m → U ≤ walk x i)

def screen (n p m J : ℕ) (t B U ε : ℝ) (x : Bits S) :=
  reserves p m x ∧ (∃ i ≤ S, actual m t (front i x) ∧ (i = S ∨ input x i = 1)) ∧
  barriers m J B U x ∧ count x = n ∧
  ∃ X, reads x X ∧ table m (T^[S] X) + t * gain x + 2 * (ε * gain x) < boundary m x

def proxy (g : Layout S cs) (M : MatchingAt) (n p m J : ℕ) (t B U ε : ℝ) :=
  g.core M n (screen n p m J t B U ε)

/-- The entire veto is kept, together with the actual tail and its binary duration. -/
def witness (n m : ℕ) (t ε : ℝ) (x : Bits S) (X Z k D : ℕ) :=
  reads x X ∧ m < k ∧ k ≤ n ∧ T^[D] Z = T^[S] X ∧ oddCount Z D = k ∧
  ∃ f b, Path Z (T^[S] X) k f b ∧
    f = 3^k / (2:ℝ)^D ∧ b = num (bits Z D)/(2:ℝ)^D ∧
    ε*gain x ≤ f*(1+((n-k:ℕ):ℝ))^2 ∧ b ≤ flow 0 x S + f/3 ∧
    ∃ Y r v c v' c', Path Y (T^[S] X) r v c ∧
      Veto n (gain x) (flow 0 x S) t r c ∧ r ≤ n ∧ k ≤ r ∧
      (∀ i < r, ¬Defeat n (T^[S] X) (gain x) (flow 0 x S) t i) ∧
      Path Y Z (r-k) v' c'

theorem false_positive {g : Layout S cs} {M : MatchingAt} {x : Bits S}
    (hn : 0 < n) (ht : 0 ≤ t) (he : 0 < ε)
    (hx : proxy g M n p m J t B U ε x) (hf : ¬actual n t x) :
    ∃ X Z k D, witness n m t ε x X Z k D := by
  obtain ⟨_,_,_,hc,X,hX,hb⟩ := g.core_self hx
  have hw : ¬ Wins (T^[S] X) n (gain x) (flow 0 x S) t := by
    intro hw
    refine hf ⟨hc,X,hX,?_⟩
    have hp := hX.2
    rw [hc] at hp
    cases n with
    | zero => omega
    | succ n => exact (record_iff hp).mpr hw
  obtain ⟨Y,r,v,c,Z,k,v',c',f,b,hr,hv,hrn,hs,hk,hkr,hp,hz,hg,hu⟩ :=
    shortest_suffix hw ht (gain_pos x) (mul_pos he (gain_pos x)) (hb.trans_le (boundary_le _ _))
  obtain ⟨D,he',hd,hf',hb'⟩ := hz.encode
  rw [count_bits] at hd
  exact ⟨X,Z,k,D,hX,hk,hkr.trans hrn,he',hd,f,b,hz,hf',hb',hg,hu,
    Y,r,v,c,v',c',hr,hv,hrn,hkr,hs,hp⟩

end
end Collatz.B2
