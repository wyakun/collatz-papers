module

public import Records.Few
public import Records.Critical
public import Records.Charges

/-! The four residual alternatives reduce to one large shortening or an event measurable before the first cut. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Rees
variable {S n p m J l d L E H b Q R u g₀ W j r k D X Z : ℕ}
    {t B U ε a : ℝ} {cs : List Cut} {w : Bits S}

def longAt (n L W r j k : ℕ) (x : Bits S) :=
  L ≤ r ∧ n-k ≤ j ∧ k ≤ n ∧ ∃ D X Z : ℕ, j+(D+r)=S ∧ bits X S=x ∧
    oddCount X j=n-k ∧ oddCount (T^[j] X) (D+r)=k ∧ oddCount Z D=k ∧
    T^[D+r] (T^[j] X)=T^[D] Z ∧ initialDifference (T^[j] X) Z r 0 ∈ offsets r W

def largeShift (n L W : ℕ) (x : Bits S) :=
  ∃ r ∈ range (S+1), ∃ j ∈ range (S+1), ∃ k ∈ range (n+1), longAt n L W r j k x

lemma large_of_depth (hs : screen n p m J t B U ε w)
    (hw : witness n m t ε w X Z k D) (hk : oddCount X j+k=n)
    (hS : j+(D+r)=S) (hL : L ≤ r) (he : 0 < ε) (hW : spanCost n S B ε ≤ W) :
    largeShift n L W w := by
  subst S
  have hc := same_k hw hs.2.2.2.1 (show j ≤ j+(D+r) by omega) hk
  rw [Nat.add_sub_cancel_left] at hc
  have hd := depth_offset hw hs.2.2.1 hc (a := r) (e := 0) (by omega) he
  have hh : |initialDifference (T^[j] X) Z r 0| ≤ (2:ℤ)^r*W := by
    exact_mod_cast hd.trans (mul_le_mul_of_nonneg_left hW (by positivity))
  refine ⟨r,mem_range.mpr (by omega),j,mem_range.mpr (by omega),k,mem_range.mpr (by omega),
    hL,by have := oddCount_le X j; omega,by omega,D,X,Z,rfl,hw.1.1,by omega,hc,
    hw.2.2.2.2.1,?_,mem_Icc.mpr (abs_le.mp hh)⟩
  rw [← iterate_split,hw.2.2.2.1]

def pastOnly (n l H R b Q : ℕ) (a : ℝ) (x : Bits S) :=
  count x=n ∧ warningPast a H R b Q (front l x)

theorem four_cases {g : Layout (l+d) cs} {M : MatchingAt} {x : Bits (l+d)}
    (h : ShortBudget (l+d) n m J l L E b Q H R u B U ε a)
    (hm : 0 < m) (hW : spanCost n (l+d) B ε ≤ W)
    (hx : unsettled g M n p m J H R g₀ t B U ε Q x) :
    largeShift n L W x ∨ pastOnly n l H R b Q a x := by
  obtain ⟨hpr,_,X,Z,k,D,j,hw,hj,hk,ho,hp⟩ := hx
  have hs := g.core_self hpr
  by_cases hL : l+d < j+D+L
  · exact .inr ⟨hs.2.2.2.1,short_warning h hm (by omega) hs hw hj hk ho hp hL⟩
  exact .inl (large_of_depth hs hw hk (r := l+d-(j+D)) (by omega) (by omega) h.eps hW)

lemma long_image {x : Bits j} {y : Bits (D+r)}
    (hx : longAt n L W r j k (Fin.append x y))
    (hc : cell cs n (num (Fin.append x y))) :
    ∃ Δ ∈ offsets r W, shortened (d := D) cs (n-k) k r Δ x y := by
  obtain ⟨_,_,hkn,D',X,Z,he,hu,hj,hk,hz,ht,hd⟩ := hx
  have : D'=D := by omega
  subst D'
  rw [append_bits] at hu
  have hh := (Fin.appendEquiv j (D+r)).injective
    (show Fin.appendEquiv j (D+r) (bits X j,bits (T^[j] X) (D+r)) = Fin.appendEquiv j (D+r) (x,y) from hu)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  refine ⟨_,hd,(count_bits _ _).trans hj,(count_bits _ _).trans hk,
    by rw [Nat.sub_add_cancel hkn]; exact hc,_,_,rfl,hz,ht,?_⟩
  simp [N,initialDifference]

end
end Collatz.B2
