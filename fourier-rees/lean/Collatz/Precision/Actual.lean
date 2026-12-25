module

public import Collatz.Precision.Simultaneous

/-!
# One choice of width for the canonical and the actual residue laws
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {u v A C ε R : ℝ} {s h p F : ℕ} {d : Law}

theorem Ready.odd (t : Ready ε u v A C s F R) (he : 0 < ε) (hC : 0 < C)
    (hs : 0 < s) (hd : d.Valid ε s) (hp : 0 < p) (hps : (p:ℝ) ≤ v*s)
    {b : ℕ} (hb : b%2 = 1) :
    |((N p:ℝ)/2) * prob hs d (Endpoint s p b) - 1| ≤ (C+8)*loss A s := by
  have hk : Fits v s 0 p := by
    rw [Fits,radius_eq,K,show M 0 = 1 by rfl,one_mul,N,Nat.cast_pow,Nat.cast_ofNat,
      ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) hps
  have e : Actual s 0 p 0 b = Endpoint s p b := by
    funext G
    simp [Actual,Endpoint,M,Nat.modEq_one]
  have ht := t.actual_pair he hC hs hd hk hp 0 hb
  rwa [e,K,show M 0 = 1 by rfl,one_mul] at ht

theorem odd (he : 0 < ε) (ha : 0 < A) (hx : Exchange) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ p : ℕ, 0 < p → (p:ℝ) ≤ v*s → ∀ b, b%2 = 1 →
          |((N p:ℝ)/2) * prob hs d (Endpoint s p b) - 1| ≤ C * loss A s := by
  obtain ⟨u,v,C,hv,hC,ht⟩ := available he ha hx
  refine ⟨v,C+8,hv,by positivity,?_⟩
  filter_upwards [ht] with s h hs d hd p hp hps b hb
  obtain ⟨_,_,t⟩ := h
  exact t.odd he hC hs hd hp hps hb

theorem pairs (he : 0 < ε) (ha : 0 < A) (hx : Exchange) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p, Fits v s h p → ∀ a b,
          |(K h p:ℝ) * prob hs d (Canonical s h p a b) - 1| ≤ C * loss A s ∧
          (0 < p → b%2 = 1 →
            |((K h p:ℝ)/2) * prob hs d (Actual s h p a b) - 1| ≤ C * loss A s) := by
  obtain ⟨u,v,C,hv,hC,ht⟩ := available he ha hx
  refine ⟨v,C+8,hv,by positivity,?_⟩
  filter_upwards [ht] with s h' hs d hd h p hk a b
  obtain ⟨_,_,t⟩ := h'
  exact ⟨t.pair he hC hs hd hk a b,fun hp hb => t.actual_pair he hC hs hd hk hp a hb⟩

end

end Collatz.Precision
