module

public import Records.Frame

/-! Sufficient geometric conditions for the two fixed reserves. They hold for a protected exterior prefix followed by any block layout and an exterior suffix. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

variable {p d S : ℕ} {cs : List Cut}

def Layout.beginsWith (p : ℕ) : {S : ℕ} → {cs : List Cut} → Layout S cs → Prop
  | _,_,.nil d => p ≤ d
  | _,_,.ext g _ => g.beginsWith p
  | _,_,.block g _ _ => g.beginsWith p

lemma front_long (hp : p ≤ S) (x : Bits S) (y : Bits d) :
    front p (Fin.append x y) = front p x := by
  rw [← front_nested hp (Nat.le_add_right S d),front_append]

lemma ending_long (hp : p ≤ d) (x : Bits S) (y : Bits d) :
    ending p (Fin.append x y) = ending p y := by
  funext i
  rw [ending,ending,dite_eq_left (by omega),dite_eq_left hp,
    show (⟨S+d-p+i.val,_⟩ : Fin (S+d)) =
      Fin.natAdd S (⟨d-p+i.val,by have := i.isLt; omega⟩ : Fin d) by
        ext; simp; omega,Fin.append_right]

lemma Layout.first_fixed (g : Layout S cs) (h : g.beginsWith p) :
    p ≤ S ∧ ∀ M : MatchingAt, ∀ x y, g.same M x y → front p x = front p y := by
  induction g with
  | nil =>
    refine ⟨h,?_⟩
    intro M x y he
    exact congrArg (front p) (show x=y from he)
  | ext g d ih | block g d _ ih =>
    obtain ⟨hp,hf⟩ := ih h
    refine ⟨by omega,?_⟩
    intro M x y he
    obtain ⟨u,v,rfl⟩ := unpack x
    obtain ⟨w,z,rfl⟩ := unpack y
    simp only [Layout.same,joinRel_apply] at he
    rw [front_long hp,front_long hp]
    exact hf M u w he.1

theorem Layout.fixed_reserves (g : Layout S cs) (h : g.beginsWith p) (hd : p ≤ d) :
    (g.ext d).Fixed p := by
  obtain ⟨hp,hf⟩ := g.first_fixed h
  refine ⟨by omega,?_⟩
  intro M x y he
  obtain ⟨u,v,rfl⟩ := unpack x
  obtain ⟨w,z,rfl⟩ := unpack y
  simp only [Layout.same,joinRel_apply] at he
  rw [front_long hp,front_long hp,ending_long hd,ending_long hd,he.2]
  exact ⟨hf M u w he.1,rfl⟩

end
end Collatz.B2
