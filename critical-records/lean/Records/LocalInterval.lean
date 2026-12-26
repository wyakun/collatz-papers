module

public import Records.Plunge

/-! The local digit estimate for every event on a short interval of input bits. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Tails
open Rees
open GapLaw (radius)

variable {α K c : ℝ} {i m n a b d S : ℕ} {cs : List Cut}

/-- The event depends only on the coordinates in [i,i+m). -/
def reads (i m : ℕ) (P : Bits S → Prop) : Prop :=
  ∀ x y, (∀ j : Fin S, i ≤ j.val → j.val < i+m → x j = y j) → P x → P y

/-- The probability of a middle event is unchanged when we forget the
two outside strings. The middle string can include additional unused bits. -/
lemma factor_middle (hm : m ≤ b) {P : Bits (a+b+d) → Prop} (hp : reads a m P) :
    ∃ F : Bits b → Prop, prob slope P = prob slope F ∧
      ∀ (x : Bits a) (z : Bits b) (y : Bits d), P (Fin.append (Fin.append x z) y) ↔ F z := by
  let F (z : Bits b) := ∃ (x : Bits a) (y : Bits d), P (Fin.append (Fin.append x z) y)
  have he (x : Bits a) (z : Bits b) (y : Bits d) :
      P (Fin.append (Fin.append x z) y) ↔ F z := by
    refine ⟨fun hx => ⟨x,y,hx⟩,?_⟩
    rintro ⟨x',y',h⟩
    refine hp _ _ ?_ h
    intro j hj hk
    let k : Fin b := ⟨j.val-a,by omega⟩
    have hj' : j = Fin.castAdd d (Fin.natAdd a k) := by
      apply Fin.ext
      change j.val = a+(j.val-a)
      omega
    rw [hj',Fin.append_left,Fin.append_left,Fin.append_right,Fin.append_right]
  refine ⟨F,?_,he⟩
  simp only [prob,E_append (a+b) d,E_append a b,he,E_const]
  congr 1
  funext z
  by_cases hz : F z <;> simp [hz]

lemma interval_bound (hl : LocalLaw α K c n) (hα : 0 < α) (hn : 0 < n)
    (o : Sides) (hw : Windows α K n S cs) (hv : 1/radius c n ≤ volume cs)
    (hi : i+m ≤ S) (hm : (m:ℝ) ≤ α*n/4) (P : Bits S → Prop) (hp : reads i m P) :
    prob slope (fun x => P x ∧ count x = n ∧ tests o cs n x) ≤
      3^cs.length * volume cs * prob slope P := by
  obtain ⟨e,d,es,ts,he,rfl,h₁,h₂,ho⟩ :=
    hw.split_gap hα hn (j := i) (D := S-(i+m)) (by omega) hm
  rw [Nat.add_zero,Nat.add_assoc] at h₂
  simp only [Nat.add_zero,Nat.add_assoc] at ho
  have hs : S = i+(m+e)+d := by omega
  subst S
  obtain ⟨F,hF,hg⟩ := factor_middle (d := d) (Nat.le_add_right m e) hp
  rw [hF]
  apply hl h₁ h₂ ho hv
  intro x z y h
  exact ⟨(hg x z y).mp h.1,by rw [← count_append]; exact h.2.1,tests_cell h.2.2⟩

/-- No record, prescribed initial bit or survival condition is required.
This also allows the whole cell to be tested beyond the last read bit. -/
theorem interval_law (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hα : 0 < α) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {i m S : ℕ} {cs : List Cut} (o : Sides),
      Windows α K n S cs → 1/radius c n ≤ volume cs →
      i+m ≤ S → (m:ℝ) ≤ α*n/4 → ∀ P : Bits S → Prop, reads i m P →
      prob slope (fun x => P x ∧ count x = n ∧ tests o cs n x) ≤
        3^cs.length * volume cs * prob slope P := by
  obtain ⟨c,hc,h⟩ := local_linear lines logs (show 0 < α/4 by positivity) hK
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hl hn
  intro i m S cs o
  exact interval_bound hl hα hn o

end Tails

end
end Collatz.B2
