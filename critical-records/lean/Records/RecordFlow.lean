module

public import Records.Concrete
public import Records.Weak

/-! A record on a realized input gives bit-time survival at threshold one quarter. The prefix condition is proved by induction along the actual odd steps. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Function Real
open Collatz.Bridge (decay decay_pos)
variable {x z y S i j n k : ℕ} {g m f b t : ℝ}

lemma duration {d e : ℕ} (he : (3:ℝ)^n/2^d = 3^n/2^e) : d=e := by
  have hp : (0:ℝ) < 3^n := by positivity
  have hu := (div_eq_div_iff (by positivity) (by positivity)).mp he
  have hh : (2:ℝ)^e = 2^d := mul_left_cancel₀ hp.ne' hu
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective hh.symm

lemma odd_mono (x : ℕ) : Monotone (oddCount x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [oddCount]
  omega

lemma Path.odd_floor (p : Path x y n g m) (hw : Wins y n g m t) :
    ∃ d, T^[d] x=y ∧ oddCount x d=n ∧ g=3^n/(2:ℝ)^d ∧
      ∀ i, 0 < i → i ≤ d → T^[i] x % 2 = 1 → 1/4 ≤ (offset x i:ℝ)/2^i := by
  induction p with
  | nil => exact ⟨0,rfl,rfl,by simp,fun i hi hi' => by omega⟩
  | @snoc z y k a g m p hy ha e ih =>
    have q : Path z y 1 (scale a) (1/(2:ℝ)^a) := by
      simpa [up] using (Path.nil z p.end_odd).snoc hy ha e
    have hw' : Wins y (k+1) (g*scale a) (m*scale a+1/2^a) t := by
      rw [show m*scale a+1/2^a = up a m by unfold scale up; ring]
      exact hw
    obtain ⟨d,hz,hk,hg,hp⟩ := ih (Wins.prefix q hw')
    obtain ⟨ht,hc⟩ := single_gap p.end_odd ha e
    have hn : oddCount x (d+a)=k+1 := by rw [oddCount_add,hz,hk,hc]
    have hf : g*scale a = 3^(k+1)/(2:ℝ)^(d+a) := by
      rw [hg,pow_add,pow_succ,scale]; ring
    refine ⟨d+a,by rw [Nat.add_comm,iterate_add_apply,hz,ht],hn,hf,?_⟩
    intro i hi hi' ho
    rcases le_or_gt i d with h|h
    · exact hp i hi h ho
    have hj : i = d+a := by
      by_contra hh
      have h₁ := odd_mono x (show d+1 ≤ i by omega)
      have h₂ := odd_mono x (show i+1 ≤ d+a by omega)
      rw [oddCount,hk,hz,p.end_odd] at h₁
      rw [oddCount,ho,hn] at h₂
      omega
    subst i
    have hpath := p.snoc hy ha e
    have he := record_floor hpath ((record_iff hpath).mpr hw)
    obtain ⟨D,_,_,he',hm⟩ := hpath.encode
    have hD : D = d+a := duration (he'.symm.trans hf)
    rwa [hm,hD,num_bits] at he

lemma actual_live {w : Bits S} (hn : 0 < n) (hw : actual n t w) :
    live (1/4) 0 w := by
  obtain ⟨hc,X,⟨rfl,hp⟩,hr⟩ := hw
  rw [hc] at hp
  have hv : Wins (T^[S] X) n (gain (bits X S)) (flow 0 (bits X S) S) t := by
    cases n with
    | zero => omega
    | succ n => exact (record_iff hp).mp hr
  obtain ⟨d,hz,_,hg,hu⟩ := hp.odd_floor hv
  unfold gain at hg
  rw [hc] at hg
  have he : S = d := duration hg
  subst d
  intro j hj hj'
  rw [flow_bits X hj']
  induction hj' using Nat.decreasingInduction with
  | self => exact hu S hj le_rfl hp.end_odd
  | of_succ j h ih =>
    by_cases ho : T^[j] X % 2 = 1
    · exact hu j hj h.le ho
    have he : T^[j] X % 2 = 0 := by omega
    have ht := ih (by omega)
    simp [offset,he,pow_succ] at ht
    rw [one_div]
    apply ht.trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
      have : 0 < (2:ℝ)^j := by positivity
      linarith)

end
end Collatz.B2
