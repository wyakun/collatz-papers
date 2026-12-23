module

public import Collatz.Bridge.Line
public import Mathlib.Data.Finset.Max

/-!
# Splitting a word at its unique minimum
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset

noncomputable section

variable (D : Line)

def Split (w d p : Word) := w = d++p ∧ D.Down d ∧ D.Up p

lemma split_exists (w : Word) : ∃ t : Word × Word, D.Split w t.1 t.2 := by
  obtain ⟨i,_,hi⟩ := exists_min_image (range (w.length+1)) (fun j => D.rise (w.take j))
    ⟨0,mem_range.mpr (by omega)⟩
  let d := w.take i
  let p := w.drop i
  have he : w = d++p := (List.take_append_drop i w).symm
  have hm (u v : Word) (h : w = u++v) : D.rise d ≤ D.rise u := by
    have ht := hi u.length (mem_range.mpr (by rw [h,List.length_append]; omega))
    rw [show w.take u.length = u by rw [h,List.take_left]] at ht
    exact ht
  refine ⟨(d,p),he,?_,?_⟩
  · change D.Down d
    intro a b hab hb
    have h₁ := hm a (b++p) (by rw [he,hab,List.append_assoc])
    rw [hab,rise_append] at h₁
    exact lt_of_le_of_ne (by linarith) (D.rise_ne hb)
  · change D.Up p
    intro a b hab ha
    have h₁ := hm (d++a) b (by rw [he,hab,List.append_assoc])
    rw [rise_append] at h₁
    exact lt_of_le_of_ne (by linarith) (D.rise_ne ha).symm

def cut (w : Word) := (D.split_exists w).choose

lemma cut_spec (w : Word) : D.Split w (D.cut w).1 (D.cut w).2 :=
  (D.split_exists w).choose_spec

variable {D} {w d p a b : Word}

lemma Split.unique (h : D.Split w d p) (h' : D.Split w a b) : d = a ∧ p = b := by
  have he := h.1.symm.trans h'.1
  rcases List.append_eq_append_iff.mp he with ⟨s,ha,hp⟩|⟨s,hd,hb⟩
  · by_cases hs : s = []
    · simp [ha,hp,hs]
    exact (not_lt.mpr (h.2.2 _ _ hp hs).le (h'.2.1 _ _ ha hs)).elim
  · by_cases hs : s = []
    · simp [hd,hb,hs]
    exact (not_lt.mpr (h'.2.2 _ _ hb hs).le (h.2.1 _ _ hd hs)).elim

lemma cut_append (hd : D.Down d) (hp : D.Up p) : D.cut (d++p) = (d,p) := by
  obtain ⟨h₁,h₂⟩ := (D.cut_spec _).unique (show D.Split (d++p) d p from ⟨rfl,hd,hp⟩)
  exact Prod.ext h₁ h₂

lemma Split.le (h : D.Split w d p) (he : w = a++b) : D.rise d ≤ D.rise a := by
  rcases List.append_eq_append_iff.mp (h.1.symm.trans he) with ⟨s,ha,hp⟩|⟨s,hd,hb⟩
  · have hu : D.Up (s++b) := hp ▸ h.2.2
    rw [ha,rise_append]
    exact le_add_of_nonneg_right hu.left.nonneg
  · exact h.2.1.le hd

lemma Split.stays (h : D.Split w d p) (x : ℝ) :
    D.Stays x w ↔ 0 < x + D.rise d :=
  ⟨fun hh => hh _ _ h.1,
    fun hh _ _ he => lt_of_lt_of_le hh (add_le_add le_rfl (h.le he))⟩

end

end Collatz.Bridge.Line
