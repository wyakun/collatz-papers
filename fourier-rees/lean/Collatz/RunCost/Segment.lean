module

public import Collatz.RunCost.Grid

/-!
# Shifting grids and black adjacency
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

open Subspace

def segment (g : Grid) (m : ℕ) : Grid where
  A j := g.A (m+j)
  C j := g.C (m+j)
  gain j := g.gain (m+j)
  powers i j := g.powers (m+i) (m+j)
  dec j := g.dec (m+j)
  inc j := g.inc (m+j)
  pos j := g.pos (m+j)

lemma segment_carry (g : Grid) (s : ℕ) (k : ℤ) (j : ℕ) :
    (segment g s).carry k j = g.carry k (s+j) := rfl

lemma segment_white (g : Grid) (s : ℕ) (δ : ℝ) (k : ℤ) :
    whiteAt (segment g s) δ k = shift (whiteAt g δ k) s := rfl

variable {g : Grid} {n H m : ℕ} {δ : ℝ}

theorem Short.segment (hs : Short g H) (hm : m+n ≤ H) :
    Short (RunCost.segment g m) n :=
  ⟨fun j hj => hs.gain (m+j) (by omega),fun j hj => hs.ratio (m+j) (by omega)⟩

theorem Short.valid (hs : Short g n) (hδ : δ < 1/18) (k : ℤ) :
    Valid n (whiteAt g δ k) (g.carry k) := by
  constructor
  · intro j hj
    have e := scaled_bound hs hj (abs_phase g k j) (abs_phase g k (j+1))
    rw [show (18:ℝ)*(1/2)=9 by norm_num] at e
    exact_mod_cast e
  intro j hj h h'
  have e := scaled_bound hs (show j < n by omega) (black_small h) (black_small h')
  have e' : |(g.carry k j:ℝ)| < 1 := by linarith only [e,hδ]
  have e'' : |g.carry k j| < 1 := by exact_mod_cast e'
  rw [abs_lt] at e''
  omega

def Enough (g : Grid) (B : Finset ℤ) (t n : ℕ) :=
  (∀ k ∈ B, k ≠ 0 ∧ 2*|k| < g.A t) ∧
  g.A t < (segment g t).growth (n-1-t)

lemma Enough.separate {B : Finset ℤ} {t : ℕ} (he : Enough g B t n)
    {k l : ℤ} (hk : k ∈ B) (hl : l ∈ B ∨ l = 0)
    (h : ∀ j, t ≤ j → j+1 < n → g.carry k j = g.carry l j) : k = l := by
  have heq : (segment g t).Same (n-1-t) k l := fun j hj => h (t+j) (by omega) (by omega)
  have ha : (segment g t).A 0 = g.A t := rfl
  apply Grid.sparse heq _ (by rw [ha]; exact he.2)
  have h₁ := (he.1 _ hk).2
  have h₂ : 2*|l| < g.A t := by
    rcases hl with hl | rfl
    · exact (he.1 _ hl).2
    simpa using (g.powers t 0).pos.1
  rw [ha]
  linarith only [h₁,h₂,abs_sub l k]

end

end Collatz.RunCost
