module

public import Weights.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Integer checker. The only free data consist of 1152 × 354294 bounded entries. All other values are functions of the indices and these entries. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

namespace Grid

def nUnits := 354294
abbrev Table := Fin 1152 → Fin nUnits → Fin (3*val)

def readV (v : Table) (i r : ℕ) : ℕ :=
  v ⟨(i-1)%1152,Nat.mod_lt _ (by decide)⟩
    ⟨(r-1-r/3)%nUnits,Nat.mod_lt _ (by decide)⟩

def pre : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,y => (range (n+3)).sup fun k =>
    let a := k+1
    if 2^a*y%3 = 1 then (cutoff + 3*pre n (((2^a*y-1)/3)%3^n)) / 2^a else 0

def ceilRoot (x y p : ℕ) := if x = 0 then 0 else Nat.nthRoot p ((x-1)/y) + 1

lemma ceilRoot_iff {x y p z : ℕ} (hy : 0 < y) (hp : p ≠ 0) :
    ceilRoot x y p ≤ z ↔ x ≤ z^p*y := by
  rw [ceilRoot]
  split
  · rename_i he
    simp [he]
  rw [Nat.succ_le_iff,Nat.nthRoot_lt_iff hp,Nat.div_lt_iff_lt_mul hy]
  omega

lemma ceilRoot_bound (x : ℕ) {y p : ℕ} (hy : 0 < y) (hp : p ≠ 0) :
    x ≤ (ceilRoot x y p)^p*y := (ceilRoot_iff hy hp).mp le_rfl

def wall (i : ℕ) := 3*mesh i+512
def divAt (a : ℕ) := 512*2^a

def coefficient (i k : ℕ) := ceilRoot
  ((pu*gu^k)^84 * wall (i-1)^41)
  ((den^k)^84 * (3*mesh (i-1))^41) 84

def tailWeight (k : ℕ) := ceilRoot (gu^k*den) (den^k) 1

def tip (i a : ℕ) := if 128*divAt a < wall i then
  ceilRoot ((25*wall i - 8*divAt a)*val) (25*wall i) 1 else 0

def boundAt (v : Table) (i r k : ℕ) :=
  let a := k+1
  let y := target r k
  if pre 13 y*divAt a < wall i*cutoff then
    max (tip i a) ((range 1152).sup fun j =>
      if mesh j*2^a < wall i ∧ wall (i-1) < mesh (j+1)*2^a
      then readV v (j+1) (y%mod12) else 0)
  else 0

def outlay (v : Table) (i r : ℕ) :=
  ∑ k ∈ range 10, coefficient i k * boundAt v i r k

def bandSum (v : Table) (i r : ℕ) :=
  ∑ k ∈ range 9, tailWeight k * readV v (i-k*128) (half^[k] r % mod12)

/-- Both inequalities are comparisons of natural numbers over finite ranges. -/
structure Checked (v : Table) : Prop where
  gap : ∀ i ∈ range 1152, ∀ r ∈ range mod12, r%3 ≠ 0 →
    outlay v (i+1) r < den * readV v (i+1) r
  cap : ∀ j ∈ range 128, ∀ r ∈ range mod12, r%3 ≠ 0 →
    25 * mesh (1024+j) * bandSum v (1025+j) r + 29*512*den*val ≤
    25 * mesh (1024+j) * rhoN * val

def Certificate := ∃ v : Table, Checked v

def pack (v : Table) : Data :=
  ⟨pre,readV v,boundAt v,coefficient,tailWeight⟩

end Grid

end
end Collatz.Weights
