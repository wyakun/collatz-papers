module

public import Collatz.GapLaw.Compositions

/-!
# The exact bijection, including the terminal position
-/

@[expose] public section

namespace Collatz.GapLaw

open Filter Topology Function Finset Fourier Rees Matching Real
open Classical

noncomputable section

variable {s : ℕ}

lemma enough (z : Fin s → ℕ) : s ≤ (ofList z).E s := (ofList z).inc.id_le _

def encode (hs : 0 < s) (z : Fin s → ℕ) : Outcome s :=
  ⟨((ofList z).E s - s,marks z),by
    change marks z ∈ words s (s+((ofList z).E s-s))
    rw [Nat.add_sub_of_le (enough z)]
    exact marks_mem hs z⟩

theorem read_encode (hs : 0 < s) (z : Fin s → ℕ) {i : ℕ} (hi : i ≤ s) :
    (read (encode hs z)).E i = (ofList z).E i := by
  obtain h|h := lt_or_eq_of_le hi
  · let f : Fin s → ℕ := fun j => (ofList z).E j.val
    have hp := (encode hs z).property
    have hm : ∀ j, f j ∈ (encode hs z).val.2 :=
      fun j => mem_image.mpr ⟨j.val,mem_range.mpr j.isLt,rfl⟩
    have he := orderEmbOfFin_unique (good.mp hp).2.1 hm
      (show StrictMono f from fun a b hab => (ofList z).inc hab)
    rw [read,position hp h,← he]
  subst i
  rw [stop]
  exact Nat.add_sub_of_le (enough z)

theorem inverse (hs : 0 < s) : RightInverse (encode hs) failures := by
  intro z
  funext i
  rw [failures,Schedule.gap,read_encode hs z i.isLt,read_encode hs z i.isLt.le]
  change (ofList z).gap i - 1 = _
  rw [list_step,Nat.add_sub_cancel]

theorem coding (hs : 0 < s) : Bijective (@failures s) :=
  ⟨failures_injective,(inverse hs).surjective⟩

/-- Total number of failures (each gap minus one). -/
theorem sum_failures (p : Outcome s) : ∑ i, failures p i = p.val.1 := by
  let F := read p
  have h (j : ℕ) : ∑ i ∈ range j, F.gap i = F.E j := by
    induction j with
    | zero => exact (sum_range_zero _).trans (start p).symm
    | succ j ih => rw [sum_range_succ,ih,← F.next]
  have he : ∑ i : Fin s, (failures p i+1) = s + p.val.1 := by
    simp_rw [failures_succ]
    rw [Fin.sum_univ_eq_sum_range (fun i => (read p).gap i),h,stop]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
  omega

end

end Collatz.GapLaw
