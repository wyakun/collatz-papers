module

public import Records.Large
public import Records.CutGap

/-! The large-shift bound retains the cell volume, including shifts too large to fit the first free interval. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Rees
open GapLaw (radius)
variable {S n r k j L W D f : ℕ} {cs : List Cut} {α K c δ : ℝ}

def DepthLaw (δ K c : ℝ) (n : ℕ) : Prop :=
  ∀ {a b r e d : ℕ} {cs ts : List Cut},
      Spaced δ K n 0 a cs → Spaced δ K n (a+b+r+e) d ts →
      (∀ i ∈ cs, i.b ≤ a+b+r+e ∨ d = 0) → 1/radius c n ≤ volume (ts ++ cs) →
      ∀ {l : ℕ}, l ≤ a+b → ∀ k U : ℕ,
      E slope (fun p : Bits (a+b) => prob slope (fun x : Bits (e+d+r) =>
        ∃ Δ ∈ offsets r U, shortened (d := e+d) (ts ++ cs) l k r Δ p x)) ≤
          (2*(U:ℝ)+1) * decay^r * (3^(ts ++ cs).length * volume (ts ++ cs))

lemma DepthLaw.part (h : DepthLaw δ K c n) (hS : j+(D+r)=S)
    (hf : ∃ (e d : ℕ) (es ts : List Cut), e+d=D ∧ ts ++ es = cs ∧
      Spaced δ K n 0 j es ∧ Spaced δ K n (j+0+r+e) d ts ∧
      (∀ i ∈ es, i.b ≤ j+0+r+e ∨ d=0))
    (hw : 1/radius c n ≤ volume cs) (hj : n-k ≤ j)
    (P : Bits S → Prop) (hp : ∀ x, P x → longAt n L W r j k x ∧ cell cs n (num x)) :
    prob slope P ≤ (2*(W:ℝ)+1)*decay^r*(3^cs.length*volume cs) := by
  obtain ⟨e,d,es,ts,rfl,rfl,h₁,h₂,ho⟩ := hf
  subst S
  have ht := h (b := 0) (r := r) h₁ h₂ ho hw (l := n-k) hj k W
  apply le_trans _ ht
  rw [prob,E_append]
  apply E_mono slope_bias
  intro x
  exact prob_mono slope_bias fun y hy => long_image (hp _ hy).1 (hp _ hy).2

lemma DepthLaw.one (h : DepthLaw (α/4) K c n) (hα : 0 < α) (hn : 0 < n)
    (hs : Windows α K n S cs) (hw : 1/radius c n ≤ volume cs)
    (hgap : (L:ℝ)+f ≤ α*n/4) (hv : decay^f ≤ volume cs)
    (P : Bits S → Prop) (hp : ∀ x, P x → longAt n L W r j k x ∧ cell cs n (num x)) :
    prob slope P ≤ (2*(W:ℝ)+1)*decay^L*(3^cs.length*volume cs) := by
  have hd := decay_bounds.1
  have hq := decay_bounds.2.le
  have hvol : 0 < volume cs := lt_of_lt_of_le (by positivity) hv
  by_cases hP : ∃ x, P x
  · obtain ⟨x,hx⟩ := hP
    obtain ⟨hL,hj,_,D,X,Z,hS,_⟩ := (hp x hx).1
    by_cases hr : (r:ℝ) ≤ α*n/4
    · apply (h.part hS (hs.split_gap hα hn hS hr) hw hj P hp).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hd.le hq hL) (by positivity)) (by positivity)
    have hw' : 1/radius c n ≤ volume [] := by
      have H := Windows.spaced (l := 0) (d := S) hα hn (by simpa using hs : Windows α K n (0+S) cs)
        (by simp; positivity)
      simpa [volume] using hw.trans H.vol.2
    have hu := h.part (W := W) (L := L) hS
      ⟨0,D,[],[],by simp,rfl,.nil _,.nil _,by simp⟩ hw' hj P
      (fun x hx => ⟨(hp x hx).1,by simp [cell]⟩)
    simp [volume] at hu
    apply hu.trans
    have hr' : L+f ≤ r := by exact_mod_cast hgap.trans (le_of_not_ge hr)
    have hm := pow_le_pow_of_le_one hd.le hq hr'
    rw [pow_add] at hm
    rw [mul_assoc (2*(W:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_left (hv.trans (le_mul_of_one_le_left hvol.le
        (one_le_pow₀ (n := cs.length) (by norm_num : (1:ℝ) ≤ 3)))) (by positivity))) (by positivity)
  rw [prob_empty _ (not_exists.mp hP)]
  positivity

def largePrice (S n W L : ℕ) :=
  ((S:ℝ)+1)*(((S:ℝ)+1)*(((n:ℝ)+1)*((2*(W:ℝ)+1)*decay^L)))

theorem DepthLaw.price (h : DepthLaw (α/4) K c n) (hα : 0 < α) (hn : 0 < n)
    (hs : Windows α K n S cs) (hw : 1/radius c n ≤ volume cs)
    (hgap : (L:ℝ)+f ≤ α*n/4) (hv : decay^f ≤ volume cs)
    (W : ℕ) (P : Bits S → Prop) (hp : ∀ x, P x → cell cs n (num x)) :
    prob slope (fun x => largeShift n L W x ∧ P x) ≤ largePrice S n W L*(3^cs.length*volume cs) := by
  let A (r j k) (x : Bits S) := longAt n L W r j k x ∧ P x
  have hu := union_price (range (S+1)) (fun r x =>
    ∃ j ∈ range (S+1), ∃ k ∈ range (n+1), A r j k x) (fun r _ =>
      union_price (range (S+1)) (fun j x => ∃ k ∈ range (n+1), A r j k x) (fun j _ =>
        union_price (range (n+1)) (A r j) (fun k _ =>
          h.one hα hn hs hw hgap hv (A r j k) (fun x hx => ⟨hx.1,hp x hx.2⟩))))
  simp only [card_range,Nat.cast_add,Nat.cast_one] at hu
  apply le_trans _ (hu.trans (le_of_eq (by unfold largePrice; ring)))
  apply prob_mono slope_bias
  rintro x ⟨⟨r,hr,j,hj,k,hk,hx⟩,hpx⟩
  exact ⟨r,hr,j,hj,k,hk,hx,hpx⟩

end
end Collatz.B2
