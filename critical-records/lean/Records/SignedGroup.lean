module

public import Records.GroupTail

/-! The conditional group estimate with the product of the individual block costs and an arbitrary bounded signed observable. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Groups
open Rees Exchange Exchange.FreeWord Matching Matching.Fibres Conditioning Fourier Fourier.Ordered
open GapLaw (radius radius_pos loss)

variable {m l d s p : ℕ} {i : Cut} {cs : List Cut} {J : MatchingAt} {v B δ : ℝ}

variable {o : Sides} {K : ℝ} {ε : ℕ → ℝ}

lemma combined {a b t v w : ℝ} (hw : 0 ≤ w)
    (ha : |a-w*b| ≤ w*δ*(v*K)) (hb : |b-v*t| ≤ v*(K-1)) :
    |a-w*v*t| ≤ w*v*(K*(1+δ)-1) := by
  rw [show a-w*v*t = (a-w*b)+w*(b-v*t) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hw]
  exact (add_le_add ha (mul_le_mul_of_nonneg_left hb hw)).trans (le_of_eq (by ring))

lemma next_block (hf : FibreAt J B v δ d) (u : Bits d) (hc : central d (count u))
    (hd : 0 < d) (hb : i.b=m+d+p) (hm : ((m+i.h:ℕ):ℝ) ≤ B*d)
    (hp : (p:ℝ) ≤ B*d) (hl : 1/radius v d ≤ i.width) (hu : i.width ≤ 1)
    (hδ : 0 ≤ δ) (old : ∀ j ∈ cs, j.b ≤ m) (o : Sides)
    (P : Sample (Bits m)) (f : Bits (m+d) → ℝ)
    (hfz : ∀ x : Bits m, knows J (fun y : Bits d => f (Fin.append x y)))
    (hunit : ∀ y, |f y| ≤ 1) (h₁ : controlled o cs P (fun _ => 1) K)
    (ih : ∀ y : Bits d, controlled o cs P (fun x => f (Fin.append x y)) K) :
    controlled o (i::cs) (join P (slice u)) f (K*(1+δ)) := by
  intro c Z
  have hw := (one_div_pos.mpr (radius_pos v d)).le.trans hl
  rw [show volume (i::cs)=i.width*volume cs by simp [volume]]
  apply combined hw _ (controlled_tail P (slice u) f ih c Z)
  have H := mean_bound P (fun x => mask_last hf u hc hd hb hm hp hl hu old o x c Z
    (fun y => f (Fin.append x y)) (hfz x) (fun _ => hunit _))
  rw [mean_scale,mean_scale] at H
  rw [joined,joined]
  exact H.trans (mul_le_mul_of_nonneg_left (no_weight P h₁ _ _) (mul_nonneg hw hδ))

def cost (ε : ℕ → ℝ) :
    {l : ℕ} → {cs : List Cut} → Layout l cs → ℝ
  | _,_,.nil _ => 1
  | _,_,.ext g _ => cost ε g
  | _,_,.block g d _ => cost ε g * (1+ε d)

def ready (J : MatchingAt) (B v : ℝ) (ε : ℕ → ℝ) :
    {l : ℕ} → {cs : List Cut} → Layout l cs → Prop
  | _,_,.nil _ => True
  | _,_,.ext g _ => ready J B v ε g
  | _,_,@Layout.block m cs g d i => ready J B v ε g ∧ FibreAt J B v (ε d) d ∧
    (∀ j ∈ cs, j.b ≤ m) ∧ 0 < d ∧ 0 ≤ ε d ∧ ((m+i.h:ℕ):ℝ) ≤ B*d ∧
    1/radius v d ≤ i.width ∧ i.width ≤ 1 ∧
    ∃ p : ℕ, i.b=m+d+p ∧ (p:ℝ) ≤ B*d

def visible (g : Layout l cs) (J : MatchingAt) (f : Bits l → ℝ) :=
  ∀ x y, g.same J x y → f x = f y

theorem signed_group (g : Layout l cs) (h : ready J B v ε g) (u : Bits l) (hu : g.regular u)
    (o : Sides) (f : Bits l → ℝ) (hf : visible g J f) (hf' : ∀ y, |f y| ≤ 1) :
    controlled o cs (conditionalWord g u) f (cost ε g) := by
  induction g with
  | nil =>
    intro c Z
    simp [checks,volume,cost]
  | @ext m cs g d ih =>
    obtain ⟨x,y,rfl⟩ := unpack u
    simp only [conditionalWord,split_pair,cost]
    simp only [Layout.regular,joinPred_apply] at hu
    apply controlled_tail
    intro z
    exact ih h x hu _ (fun a b he => hf _ _ (by simp [Layout.same,he])) (fun _ => hf' _)
  | @block m cs g d i ih =>
    obtain ⟨x,y,rfl⟩ := unpack u
    simp only [conditionalWord,split_pair,cost]
    simp only [Layout.regular,joinPred_apply] at hu
    obtain ⟨h,hF,old,hd,hε,hm,hl,hr,p,hb,hp⟩ := h
    apply next_block hF y hu.2 hd hb hm hp hl hr hε old o _ f _ hf'
    · exact ih h x hu.1 _ (fun _ _ _ => rfl) (by simp)
    · intro z
      exact ih h x hu.1 _ (fun a b he => hf _ _ (by simp [Layout.same,he])) (fun _ => hf' _)
    intro z a b he ht
    exact hf _ _ (by simp [Layout.same,(g.same_equiv J).refl z,he,ht])

end Groups

end
end Collatz.B2
