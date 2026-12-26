module

public import Records.Successive
public import Records.Precision

/-! Grouping real bit strings into fixed exterior strings and free blocks. Each group fixes the external letters and the count in every block. The observation then records all unordered matched pairs. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Matching Matching.Fibres
open GapLaw (radius radius_pos loss)

inductive Layout : ℕ → List Cut → Type
  | nil (d : ℕ) : Layout d []
  | ext {m : ℕ} {cs : List Cut} (g : Layout m cs) (d : ℕ) : Layout (m+d) cs
  | block {m : ℕ} {cs : List Cut} (g : Layout m cs) (d : ℕ) (i : Cut) :
    Layout (m+d) (i::cs)

variable {l m d : ℕ} {cs : List Cut} {J : MatchingAt} {B v δ : ℝ}

def joinPred (P : Bits m → Bits d → Prop) (x : Bits (m+d)) :=
  let z := (Fin.appendEquiv m d).symm x
  P z.1 z.2

def joinRel (R : Bits m → Bits m → Prop) (S : Bits d → Bits d → Prop)
    (x y : Bits (m+d)) :=
  let z := (Fin.appendEquiv m d).symm x
  let w := (Fin.appendEquiv m d).symm y
  R z.1 w.1 ∧ S z.2 w.2

@[simp] lemma joinPred_apply (P : Bits m → Bits d → Prop) (x : Bits m) (y : Bits d) :
    joinPred P (Fin.append x y) ↔ P x y := by
  change joinPred P (Fin.appendEquiv m d (x,y)) ↔ _
  simp [joinPred]

@[simp] lemma joinRel_apply (R : Bits m → Bits m → Prop) (S : Bits d → Bits d → Prop)
    (x u : Bits m) (y v : Bits d) :
    joinRel R S (Fin.append x y) (Fin.append u v) ↔ R x u ∧ S y v := by
  change joinRel R S (Fin.appendEquiv m d (x,y)) (Fin.appendEquiv m d (u,v)) ↔ _
  simp [joinRel]

lemma unpack (x : Bits (m+d)) : ∃ u : Bits m, ∃ v : Bits d, x = Fin.append u v := by
  obtain ⟨⟨u,v⟩,h⟩ := (Fin.appendEquiv m d).surjective x
  exact ⟨u,v,h.symm⟩

def Layout.regular : {l : ℕ} → {cs : List Cut} → Layout l cs → Bits l → Prop
  | _, _, .nil _ => fun _ => True
  | _, _, .ext g d => joinPred (fun x (_ : Bits d) => g.regular x)
  | _, _, .block g d _ => joinPred (fun x (y : Bits d) => g.regular x ∧ central d (count y))

def Layout.same (J : MatchingAt) : {l : ℕ} → {cs : List Cut} → Layout l cs → Bits l → Bits l → Prop
  | _, _, .nil _ => Eq
  | _, _, .ext g d => joinRel (g.same J) (Eq (α := Bits d))
  | _, _, .block g d _ => joinRel (g.same J)
    (fun x y : Bits d => count x = count y ∧ tag J x = tag J y)

def Layout.Accepts (g : Layout l cs) (J : MatchingAt) (F : Bits l → Prop) :=
  (∀ x, F x → g.regular x) ∧ ∀ x y, g.same J x y → F x → F y

lemma Layout.same_equiv (g : Layout l cs) (J : MatchingAt) : Equivalence (g.same J) := by
  induction g with
  | nil => exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  | ext g d ih =>
    unfold Layout.same
    exact ⟨fun _ => ⟨ih.refl _,rfl⟩,fun h => ⟨ih.symm h.1,h.2.symm⟩,
      fun h h' => ⟨ih.trans h.1 h'.1,h.2.trans h'.2⟩⟩
  | block g d i ih =>
    unfold Layout.same
    exact ⟨fun _ => ⟨ih.refl _,rfl,rfl⟩,fun h => ⟨ih.symm h.1,h.2.1.symm,h.2.2.symm⟩,
      fun h h' => ⟨ih.trans h.1 h'.1,h.2.1.trans h'.2.1,h.2.2.trans h'.2.2⟩⟩

lemma Layout.same_data (g : Layout l cs) {x y : Bits l} (h : g.same J x y) :
    count x = count y ∧ (g.regular x ↔ g.regular y) := by
  induction g with
  | nil => cases (show x=y from h); exact ⟨rfl,Iff.rfl⟩
  | @ext m cs g d ih =>
    obtain ⟨u,v,rfl⟩ := unpack x
    obtain ⟨w,z,rfl⟩ := unpack y
    simp only [Layout.same,joinRel_apply] at h
    obtain ⟨hh,hr⟩ := ih h.1
    simp only [count_append,Layout.regular,joinPred_apply,hh,hr,h.2,and_self]
  | @block m cs g d i ih =>
    obtain ⟨u,v,rfl⟩ := unpack x
    obtain ⟨w,z,rfl⟩ := unpack y
    simp only [Layout.same,joinRel_apply] at h
    obtain ⟨hh,hr⟩ := ih h.1
    simp only [count_append,Layout.regular,joinPred_apply,hh,hr,h.2.1,and_self]

def Layout.Ready (J : MatchingAt) (B v δ : ℝ) :
    {l : ℕ} → {cs : List Cut} → Layout l cs → Prop
  | _,_,.nil _ => True
  | _,_,.ext g _ => g.Ready J B v δ
  | _,_,@Layout.block m cs g d i => g.Ready J B v δ ∧ FibreAt J B v δ d ∧
    (∀ j ∈ cs, j.b ≤ m) ∧ 0 < d ∧ ((m+i.h:ℕ):ℝ) ≤ B*d ∧
    1/radius v d ≤ i.width ∧ i.width ≤ 1 ∧
    ∃ p : ℕ, i.b=m+d+p ∧ (p:ℝ) ≤ B*d

lemma Layout.volume_pos (g : Layout l cs) (h : g.Ready J B v δ) : 0 < volume cs := by
  induction g with
  | nil => simp [volume]
  | ext g d ih => exact ih h
  | block g d i ih =>
    have hw := (one_div_pos.mpr (radius_pos v d)).trans_le h.2.2.2.2.2.1
    exact mul_pos hw (ih h.1)

theorem Layout.law (g : Layout l cs) (h : g.Ready J B v δ) (hδ : 0 ≤ δ) (o : Sides)
    {F : Bits l → Prop} (hF : g.Accepts J F) : joint o cs F δ := by
  induction g with
  | nil =>
    intro c Z
    simp [withTests,checks,volume,budget]
  | @ext m cs g d ih =>
    apply joint_tail
    intro y
    apply ih h
    constructor
    · intro x hx
      simpa only [Layout.regular,joinPred_apply] using hF.1 _ hx
    exact fun x u hx => hF.2 _ _ (by simp [Layout.same,hx])
  | @block m cs g d i ih =>
    obtain ⟨hg,hf,ho,hd,hm,hl,hu,p,hb,hp⟩ := h
    have hr (x : Bits m) (y : Bits d) (hx : F (Fin.append x y)) :
        g.regular x ∧ central d (count y) := by
      simpa only [Layout.regular,joinPred_apply] using hF.1 _ hx
    refine joint_step o hf hδ hd hb hm hp hl hu ho (g.volume_pos hg).le F g.regular hr ?_ ?_ ?_
    · intro x y z hc ht
      apply hF.2
      simp [Layout.same,hc,ht,(g.same_equiv J).refl x]
    · exact ih hg ⟨fun _ h => h,fun _ _ he => (g.same_data he).2.mp⟩
    intro y
    apply ih hg
    exact ⟨fun x hx => (hr x y hx).1,fun x u hx => hF.2 _ _ (by simp [Layout.same,hx])⟩

end
end Collatz.B2
