module

public import Collatz.Rates.Slope
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Count

/-!
# Binary words and moving heights

The sign is retained when the word is unchanged and reversed
when we read the pre-minimum piece backwards.
-/

@[expose] public section

namespace Collatz.Bridge

abbrev Word := List Bool

structure Line where
  q : ℝ
  e : ℝ
  sign : e ≠ 0
  free : ∀ (k n : ℕ), 0 < n → (k:ℝ) ≠ n*q

open Real

theorem slope_free (k n : ℕ) (hn : 0 < n) : (k:ℝ) ≠ n*Rates.slope := by
  intro h
  have h3 : 0 < log 3 := log_pos (by norm_num)
  rw [Rates.slope,← mul_div_assoc,eq_div_iff h3.ne',← log_pow,← log_pow] at h
  have he : 3^k = (2:ℕ)^n := by
    exact_mod_cast (log_injOn_pos (show 0 < (3:ℝ)^k by positivity)
      (show 0 < (2:ℝ)^n by positivity) h)
  have ho : Odd ((3:ℕ)^k) := Odd.pow (by decide : Odd (3:ℕ))
  have hv : Even ((2:ℕ)^n) := Even.pow_of_ne_zero (by decide) hn.ne'
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := hv
  omega

noncomputable def standard : Line := ⟨Rates.slope, 1, one_ne_zero, slope_free⟩

namespace Line

noncomputable section

def flip (D : Line) : Line := ⟨D.q,-D.e,neg_ne_zero.mpr D.sign,D.free⟩

def rise (D : Line) (w : Word) := D.e * ((w.count true : ℝ) - w.length * D.q)

def Up (D : Line) (w : Word) :=
  ∀ u v : Word, w = u++v → u ≠ [] → 0 < D.rise u

def Down (D : Line) (w : Word) :=
  ∀ u v : Word, w = u++v → v ≠ [] → D.rise v < 0

def Stays (D : Line) (a : ℝ) (w : Word) :=
  ∀ u v : Word, w = u++v → 0 < a + D.rise u

variable (D : Line)

@[simp] lemma rise_nil : D.rise [] = 0 := by simp [rise]

lemma rise_append (u v : Word) : D.rise (u++v) = D.rise u + D.rise v := by
  unfold rise
  rw [List.count_append,List.length_append]
  push_cast
  ring

lemma rise_ne {w : Word} (hw : w ≠ []) : D.rise w ≠ 0 :=
  mul_ne_zero D.sign (sub_ne_zero.mpr (D.free _ _ (List.length_pos_iff.mpr hw)))

lemma rise_flip (w : Word) : D.flip.rise w.reverse = -D.rise w := by
  simp [rise,flip]

lemma up_reverse (w : Word) : D.flip.Up w.reverse ↔ D.Down w := by
  constructor
  · intro h u v he hv
    have h1 := h v.reverse u.reverse (by rw [he,List.reverse_append])
      (by simpa using hv)
    rwa [rise_flip,neg_pos] at h1
  · intro h u v he hu
    have h1 := h v.reverse u.reverse (by rw [← List.reverse_append,← he,List.reverse_reverse])
      (by simpa using hu)
    simpa [rise,flip] using h1

variable {D} {u v w : Word}

lemma Up.pos (h : D.Up w) (hw : w ≠ []) : 0 < D.rise w :=
  h w [] (List.append_nil _).symm hw

lemma Up.nonneg (h : D.Up w) : 0 ≤ D.rise w := by
  by_cases hw : w = []
  · simp [hw]
  exact (h.pos hw).le

lemma Up.left (h : D.Up (u++v)) : D.Up u := by
  intro a b he ha
  exact h a (b++v) (by rw [he,List.append_assoc]) ha

lemma Down.neg (h : D.Down w) (hw : w ≠ []) : D.rise w < 0 :=
  h [] w rfl hw

lemma Down.nonpos (h : D.Down w) : D.rise w ≤ 0 := by
  by_cases hw : w = []
  · simp [hw]
  exact (h.neg hw).le

lemma Down.le (h : D.Down w) (he : w = u++v) : D.rise w ≤ D.rise u := by
  by_cases hv : v = []
  · simp [he,hv]
  have hh := h _ _ he hv
  rw [he,rise_append]
  exact le_of_lt (add_lt_of_neg_right _ hh)

end

end Line

end Collatz.Bridge
