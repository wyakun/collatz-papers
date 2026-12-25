module

public import Collatz.Moment.Short
public import Collatz.Subspace.Scaled

/-!
# From a separating segment to a saving for nonzero frequencies
-/

@[expose] public section

namespace Collatz.Moment

open Finset Fourier

noncomputable section

open Subspace

lemma zero_carry (g : Grid) (j : ℕ) : g.carry 0 j = 0 := by
  have hn (i : ℕ) : g.num 0 i = 0 := by
    have h : 0 ≤ g.A i := (g.powers i i).pos.1.le
    simp [Grid.num,numerator,centered,h]
  rw [Grid.carry,hn,hn,mul_zero,sub_zero,Int.zero_ediv]

variable {B : Finset ℤ} {g : Grid} {s n : ℕ} {v : ℝ}

def Narrow (B : Finset ℤ) (s : ℕ) (v : ℝ) :=
  ∀ k ∈ B, k ≠ 0 ∧ |(k:ℝ)| ≤ 2^(v*s)

/-- Equality of records only has to imply equality of carries
on the separating subinterval. -/
lemma record_inj {D : Type*} (e : ℤ → D)
    (hB : Narrow B s v) (hg : Separated g n s v)
    (he : ∀ k ∈ B, ∀ k' ∈ B, e k = e k' → g.Same n k k') :
    Set.InjOn e B :=
  fun k hk k' hk' hh => hg k k' (hB _ hk).2 (hB _ hk').2 (he k hk k' hk' hh)

lemma paid (hB : Narrow B s v) (hg : Separated g n s v)
    {k : ℤ} (hk : k ∈ B) : ∃ j < n, g.carry k j ≠ 0 := by
  by_contra! h
  apply (hB k hk).1
  exact hg k 0 (hB k hk).2 (by rw [Int.cast_zero,abs_zero]; positivity)
    (fun j hj => (h j hj).trans (zero_carry g j).symm)

variable {A C X L b μ : ℝ}

lemma separated_block {D : Type*} (hB : Narrow B s v) (hg : Separated g n s v)
    (book : Finset D) (e : ℤ → D) (price : D → ℝ) (c : ℤ → ℝ)
    (hx : 0 < X) (ha : 0 ≤ A) (hb : μ+C*A ≤ b)
    (hin : ∀ k ∈ B, e k ∈ book)
    (he : ∀ k ∈ B, ∀ k' ∈ B, e k = e k' → g.Same n k k')
    (hc : ∀ k ∈ B, 0 ≤ c k ∧ price (e k) = c k)
    (hs : ∀ k ∈ B, ∀ j < n, g.carry k j ≠ 0 → Real.log X ≤ C*c k)
    (hl : ∑ d ∈ book, Real.exp (-μ*price d) ≤ L) :
    ∑ k ∈ B, Real.exp (-b*c k) ≤ X^(-A)*L := by
  refine reserve B c hx ha hb ?_ (code_sum B book e c price hin
    (record_inj e hB hg he) (fun k hk => (hc k hk).2) hl)
  intro k hk
  obtain ⟨j,hj,hn⟩ := paid hB hg hk
  exact ⟨(hc k hk).1,hs k hk j hj hn⟩

end

end Collatz.Moment
