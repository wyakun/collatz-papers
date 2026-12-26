module

public import Records.IntegerCode
public import Collatz.GapLaw.Probability

/-! Change of law for every selection of schedules. The geometric law is the normalized mixture of the predecessor paper, including the exact product identity. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Gaps
open Rees Matching IntegerWindow Starts Fourier

variable {n S X d : ℕ} {w : Bits S} {P : Schedule → Prop}

def restrictTime (n S : ℕ) (P : Schedule → Prop) (F : Schedule) :=
  F.E n=S ∧ P F

def selected (n : ℕ) (P : Schedule → Prop) (w : Bits S) :=
  Starts.marks w ∈ words n S ∧ P (schedule S (Starts.marks w))

lemma read_count (hw : Starts.marks w ∈ words n S) : count w = n := by
  obtain ⟨X,rfl⟩ := realize w
  rw [count_bits,← dates_card,← marks_bits]
  exact (good.mp hw).2.1

lemma piece (hn : 0 < n) (d : ℕ) (P : Schedule → Prop) :
    GapLaw.Law.weight n (.geometric (Rates.slope⁻¹)) d * GapLaw.value hn d P =
    ∑ W ∈ words n (n+d), if P (schedule (n+d) W) then wordMass n (n+d) else 0 := by
  rw [GapLaw.value,Sample.prob,Sample.mean,mul_sum]
  change (∑ W ∈ words n (n+d), GapLaw.mass _ _ d * _) = _
  apply sum_congr rfl
  intro W hw
  by_cases hp : P (schedule (n+d) W)
  · rw [ite_eq_left hp,ite_eq_left hp,mul_one]
    change GapLaw.mass _ _ _ * (((words n (n+d)).card:ℝ)⁻¹) = _
    have hc := card_pos.mpr (Matching.inhabited hn (Nat.le_add_right n d))
    have he : 0 < ((words n (n+d)).card:ℝ) := by exact_mod_cast hc
    rw [GapLaw.mass,wordMass,Nat.add_sub_cancel_left,inv_inv]
    field_simp
  simp [hp]

theorem sample_eq (hn : 0 < n) (hs : n ≤ S) (P : Schedule → Prop) :
    GapLaw.prob hn (.geometric (Rates.slope⁻¹)) (restrictTime n S P) =
      prob slope (selected n P (S := S)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [GapLaw.prob,tsum_eq_single d]
  · rw [piece,prob_sum,← sum_filter,← sum_filter]
    symm
    apply sum_bij (fun w _ => Starts.marks w)
    · intro w hw
      obtain ⟨h,hp⟩ := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨h,terminal h,hp⟩
    · exact fun _ _ _ _ => mark_inj
    · intro W hw
      obtain ⟨h,_,hp⟩ := mem_filter.mp hw
      let X := lift n (n+d) 0 W
      have he : Starts.marks (bits X (n+d)) = W :=
        (marks_bits X _).trans (lift_data h 0).1
      exact ⟨_,mem_filter.mpr ⟨mem_univ _,by rw [selected,he]; exact ⟨h,hp⟩⟩,he⟩
    intro w hw
    have he := ((mem_filter.mp hw).2).1
    rw [wt,read_count he,wordMass]
  intro d' hd'
  rw [piece]
  apply sum_eq_zero
  intro W hW
  exact ite_eq_right (fun h => hd' (Nat.add_left_cancel ((terminal hW).symm.trans h.1)))

end Gaps

end
end Collatz.B2
