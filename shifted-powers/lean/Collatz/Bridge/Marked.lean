module

public import Collatz.Bridge.Cut

/-!
# Positive paths with a marked step

If a ends at the mark and the remaining word splits at its
minimum as dp, move d to the front. The new first word da
has positive total height. It need not have positive prefixes.
-/

@[expose] public section

namespace Collatz.Bridge.Line

noncomputable section

variable {D : Line} {a v d p : Word}

lemma Up.after (h : D.Up (a++v)) (ha : a ≠ []) : D.Stays (D.rise a) v := by
  intro u w he
  rw [← rise_append]
  exact h _ _ (by rw [he,List.append_assoc]) (by simp [ha])

lemma Up.extend (h : D.Up a) (hv : D.Stays (D.rise a) v) : D.Up (a++v) := by
  intro u w he hu
  rcases List.append_eq_append_iff.mp he with ⟨s,hs,hw⟩|⟨s,hs,_⟩
  · rw [hs,rise_append]
    exact hv s w hw
  · exact h _ _ hs hu

variable (D)

def Marked (x : Word × Word) := x.1 ≠ [] ∧ D.Up (x.1++x.2)

def Two (x : Word × Word) := 0 < D.rise x.1 ∧ D.Up x.2

def move (x : Word × Word) : Word × Word :=
  ((D.cut x.2).1 ++ x.1, (D.cut x.2).2)

def undo (x : Word × Word) : Word × Word :=
  ((D.cut x.1).2, (D.cut x.1).1 ++ x.2)

variable {D} {x : Word × Word}

lemma Marked.two (h : D.Marked x) : D.Two (D.move x) := by
  have hs := D.cut_spec x.2
  have h₀ := (hs.stays (D.rise x.1)).mp (h.2.after h.1)
  refine ⟨?_,hs.2.2⟩
  simp only [move,rise_append]
  rwa [add_comm]

lemma Two.marked (h : D.Two x) : D.Marked (D.undo x) := by
  have hs := D.cut_spec x.1
  have h₀ := h.1
  conv at h₀ => rhs; rw [hs.1,rise_append]
  constructor
  · change (D.cut x.1).2 ≠ []
    intro he
    rw [he,rise_nil,add_zero] at h₀
    exact not_lt.mpr hs.2.1.nonpos h₀
  · apply hs.2.2.extend
    have hd : D.Split ((D.cut x.1).1++x.2) (D.cut x.1).1 x.2 :=
      ⟨rfl,hs.2.1,h.2⟩
    apply (hd.stays _).mpr
    rwa [add_comm]

lemma Marked.left_inverse (h : D.Marked x) : D.undo (D.move x) = x := by
  have hs := D.cut_spec x.2
  simp only [move,undo,cut_append hs.2.1 h.2.left,← hs.1,Prod.mk.eta]

lemma Two.right_inverse (h : D.Two x) : D.move (D.undo x) = x := by
  have hs := D.cut_spec x.1
  simp only [move,undo,cut_append hs.2.1 h.2,← hs.1,Prod.mk.eta]

lemma move_length (D : Line) (x : Word × Word) :
    (D.move x).1.length + (D.move x).2.length = x.1.length + x.2.length := by
  have he := congrArg List.length (D.cut_spec x.2).1
  simp only [move,List.length_append] at he ⊢
  omega

lemma move_rise (D : Line) (x : Word × Word) :
    D.rise (D.move x).1 + D.rise (D.move x).2 = D.rise x.1 + D.rise x.2 := by
  have he := congrArg D.rise (D.cut_spec x.2).1
  simp only [move,rise_append] at he ⊢
  linarith

lemma move_count (D : Line) (x : Word × Word) :
    (D.move x).1.count true + (D.move x).2.count true = x.1.count true + x.2.count true := by
  have he := congrArg (List.count true) (D.cut_spec x.2).1
  simp only [move,List.count_append] at he ⊢
  omega

end

end Collatz.Bridge.Line
