module

public import Collatz.Watch.Polynomial

/-!
# Continuing after the first record
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

def Apart (g : Grid) (H : ℕ) (B : Finset ℤ) : Prop :=
  ∀ k ∈ B, ∀ l ∈ B, g.Same (H-1) k l → charge g k H = charge g l H → k = l

def mass (g : Grid) (H : ℕ) (k : ℤ) := exp (-21*charge g k H)

variable {g : Grid} {H r : ℕ} {B : Finset ℤ}

theorem remaining (ha : Apart g H B) (hs : Short g (3*H))
    (hg : ∀ j < 3*H, g.gain j = 4) (hr : r < 2*H) (a : Label r) :
    Apart (segment g (length r)) (H-length r)
      ((B.filter fun k => cut g k H = r).filter fun k => tag g k r = a) := by
  intro k hk l hl he hj
  obtain ⟨hk,ht⟩ := mem_filter.mp hk
  obtain ⟨hl,ht'⟩ := mem_filter.mp hl
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  obtain ⟨hl,hl'⟩ := mem_filter.mp hl
  have hd : δ < 1/18 := by norm_num [δ]
  have h₁ (q : ℤ) (hq : cut g q H = r) (j : ℕ) (hj : j < r) :=
    before (hs.valid hd q) hg (by omega : 2*H ≤ 3*H) (hj.trans_eq hq.symm) (hq.trans_lt hr)
  have h₂ := tag_carries hs hg (h₁ k hk') (h₁ l hl') (ht.trans ht'.symm) (room hr)
  apply ha k hk l hl
  · intro j hj'
    rcases lt_or_ge j (length r) with hi|hi
    · exact h₂ j hi
    have hh := he (j-length r) (by omega)
    rwa [segment_carry,segment_carry,Nat.add_sub_of_le hi] at hh
  rw [pay hk' hr,pay hl' hr,hj]

theorem unfinished_mass (ha : Apart g H B) (hs : Short g (3*H)) :
    ∑ k ∈ B with cut g k H = 2*H, mass g H k ≤ 1 := by
  let T := B.filter fun k => cut g k H = 2*H
  have hd : δ < 1/18 := by norm_num [δ]
  have h₀ (k : ℤ) (hk : k ∈ T) (i : ℕ) (hi : i < H-1) : g.carry k i = 0 := by
    have hb := unfinished (mem_filter.mp hk).2.ge
    exact (hs.valid hd k).black _ (by omega) (hb _ (by omega)) (hb _ (by omega))
  have hc : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro k hk l hl
    have h₁ := mem_filter.mp hk
    have h₂ := mem_filter.mp hl
    exact ha k h₁.1 l h₂.1 (fun i hi => (h₀ k hk i hi).trans (h₀ l hl i hi).symm)
      (by rw [free h₁.2.ge,free h₂.2.ge])
  change ∑ k ∈ T, mass g H k ≤ 1
  have hm (k : ℤ) (hk : k ∈ T) : mass g H k = 1 := by
    rw [mass,free (mem_filter.mp hk).2.ge,mul_zero,exp_zero]
  rw [sum_congr rfl hm,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

end

end Collatz.Watch
