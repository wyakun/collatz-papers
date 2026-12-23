module

public import Collatz.Bridge.Law

/-!
# Compatibility with the moving lattice

The opposite sign changes the height, not the time. Equality of
a pair of truncated ladder levels would impose equality of times.
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Classical Rates

variable {D : Line} {m n j l : ℕ} {x y u v a b : ℝ}

def Regular (D : Line) : Prop := Bias D.q ∧ (D.e = 1 ∨ D.e = -1)

lemma regular_standard : standard.Regular := ⟨slope_bias,Or.inl rfl⟩

lemma Regular.flip (h : D.Regular) : D.flip.Regular := by
  refine ⟨h.1,?_⟩
  change -D.e = 1 ∨ -D.e = -1
  rcases h.2 with e|e <;> simp [e]

lemma Regular.abs (h : D.Regular) (x : ℝ) : |D.e*x| = |x| := by
  rcases h.2 with e|e <;> simp [e]

def Compatible (D : Line) (n : ℕ) (x : ℝ) := ∃ k : ℤ, x = D.e * ((k:ℝ)-n*D.q)

lemma level_compatible (h : x ∈ D.levels n) : D.Compatible n x := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  exact ⟨(w.count true : ℤ),by rw [rise,mem_bag.mp hw,Int.cast_natCast]⟩

lemma Compatible.flip (h : D.flip.Compatible n x) : D.Compatible n (-x) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by rw [hk,Line.flip]; dsimp; ring⟩

lemma Compatible.neg (h : D.Compatible n x) : D.flip.Compatible n (-x) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by rw [hk,Line.flip]; dsimp; ring⟩

lemma Compatible.add (hx : D.Compatible m x) (hy : D.Compatible n y) :
    D.Compatible (m+n) (x+y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨k,hk⟩ := hy
  refine ⟨i+k,?_⟩
  rw [hi,hk,Int.cast_add,Nat.cast_add]
  ring

lemma Compatible.sub (hx : D.Compatible m x) (hy : D.Compatible n y) (hn : n ≤ m) :
    D.Compatible (m-n) (x-y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨k,hk⟩ := hy
  refine ⟨i-k,?_⟩
  rw [hi,hk,Int.cast_sub,Nat.cast_sub hn]
  ring

lemma Compatible.zero (h : D.Compatible n 0) (hq : 0 < D.q) : n = 0 := by
  obtain ⟨k,hk⟩ := h
  by_contra hn
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hk.symm).resolve_left D.sign)
  have hh : 0 ≤ (k : ℝ) := by rw [he]; positivity
  have hi : 0 ≤ k := by exact_mod_cast hh
  exact D.free k.toNat n hpos (by rw [← Int.cast_natCast,Int.toNat_of_nonneg hi,he])

lemma Compatible.unique (hx : D.Compatible m x) (hy : D.Compatible n x)
    (hq : 0 < D.q) : m=n := by
  rcases le_total n m with h|h
  · have he := hx.sub hy h
    rw [sub_self] at he
    have := he.zero hq
    omega
  · have he := hy.sub hx h
    rw [sub_self] at he
    have := he.zero hq
    omega

theorem no_tie (hq : 0 < D.q) (hab : D.Compatible n (b-a))
    (hu : u ∈ D.flip.levels j) (hv : v ∈ D.levels l) (hn : j+l < n) :
    b-v ≠ a-u := by
  intro he
  have hc := (level_compatible hu).flip.add (level_compatible hv)
  rw [show -u+v = b-a by linarith] at hc
  exact hn.ne (hc.unique hab hq)

end Collatz.Bridge.Line
