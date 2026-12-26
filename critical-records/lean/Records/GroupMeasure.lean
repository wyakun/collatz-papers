module

public import Records.WordSamples

/-! The exact conditional distribution on each exterior and tuple of block counts. Concatenation leaves each external bit fixed and inserts an independent uniform word on each count slice. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Groups
open Rees Exchange Exchange.FreeWord Matching Matching.Fibres Conditioning Fourier Fourier.Ordered
open GapLaw (radius radius_pos loss)

variable {m l d s p : ℕ} {i : Cut} {cs : List Cut} {J : MatchingAt} {v B δ : ℝ}

def agree : {l : ℕ} → {cs : List Cut} → Layout l cs → Bits l → Bits l → Prop
  | _,_,.nil _ => Eq
  | _,_,.ext g d => joinRel (agree g) (Eq (α := Bits d))
  | _,_,.block g d _ => joinRel (agree g) (fun x y : Bits d => count x = count y)

def conditionalWord : {l : ℕ} → {cs : List Cut} → Layout l cs →
    Bits l → Sample (Bits l)
  | _,_,.nil _ => point
  | _,_,@Layout.ext m _ g d => fun w =>
    let z := (Fin.appendEquiv m d).symm w
    join (conditionalWord g z.1) (point z.2)
  | _,_,@Layout.block m _ g d _ => fun w =>
    let z := (Fin.appendEquiv m d).symm w
    join (conditionalWord g z.1) (slice z.2)

def groupMass : {l : ℕ} → {cs : List Cut} → Layout l cs → Bits l → ℝ
  | _,_,.nil _ => wt slope
  | _,_,@Layout.ext m _ g d => fun w =>
    let z := (Fin.appendEquiv m d).symm w
    groupMass g z.1 * wt slope z.2
  | _,_,@Layout.block m _ g d _ => fun w =>
    let z := (Fin.appendEquiv m d).symm w
    groupMass g z.1 * atom slope d (count z.2)

@[simp] lemma split_pair (x : Bits m) (y : Bits d) :
    (Fin.appendEquiv m d).symm (Fin.append x y) = (x,y) :=
  (Fin.appendEquiv m d).symm_apply_apply (x,y)

theorem group_factor (g : Layout l cs) (w : Bits l) (f : Bits l → ℝ) :
    E slope (fun x => if agree g x w then f x else 0) =
    groupMass g w * (conditionalWord g w).mean f := by
  induction g with
  | nil =>
    rw [E,sum_eq_single_of_mem w (mem_univ w)]
    · simp [agree,groupMass,conditionalWord]
    intro z _ hz
    simp [agree,hz]
  | @ext m cs g d ih =>
    obtain ⟨u,v,rfl⟩ := unpack w
    simp only [E_append m d,agree,joinRel_apply,groupMass,split_pair,
      conditionalWord,joined,point_apply]
    rw [mul_right_comm,← ih,mul_comm,← E_mul]
    apply E_congr
    intro x
    by_cases hx : agree g x u <;> simp [hx,E,mul_ite]
  | @block m cs g d i ih =>
    obtain ⟨u,v,rfl⟩ := unpack w
    simp only [E_append m d,agree,joinRel_apply,groupMass,split_pair,
      conditionalWord,joined,slice_mean]
    rw [mul_right_comm,← ih,mul_comm,← E_mul]
    apply E_congr
    intro x
    by_cases hx : agree g x u
    · simp only [hx,true_and,ite_true,conditional slope (count_le v)]
    simp [hx]

theorem group_probability (g : Layout l cs) (w : Bits l) :
    prob slope (fun x => agree g x w) = groupMass g w := by
  rw [prob,group_factor,Sample.mean_const,mul_one]

lemma group_positive (g : Layout l cs) (w : Bits l) : 0 < groupMass g w := by
  induction g with
  | nil => exact wt_pos slope_bias w
  | ext g d ih =>
    obtain ⟨u,v,rfl⟩ := unpack w
    simp only [groupMass,split_pair]
    exact mul_pos (ih _) (wt_pos slope_bias _)
  | block g d i ih =>
    obtain ⟨u,v,rfl⟩ := unpack w
    simp only [groupMass,split_pair]
    exact mul_pos (ih _) (mean_pos slope_bias (count_le v))

end Groups

end
end Collatz.B2
