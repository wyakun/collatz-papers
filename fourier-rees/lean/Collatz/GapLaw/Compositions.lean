module

public import Collatz.GapLaw.Width

/-!
# Encoding positive gaps by the total and the ordered one positions
-/

@[expose] public section

namespace Collatz.GapLaw

open Filter Topology Function Finset Fourier Rees Matching Real
open Classical

noncomputable section

/-- The first coordinate counts the failures, so the total is s+n. -/
def Outcome (s : ℕ) := {p : ℕ × Word // p.2 ∈ words s (s+p.1)}

variable {s : ℕ}

def read (p : Outcome s) := schedule (s+p.val.1) p.val.2

def failures (p : Outcome s) (i : Fin s) := (read p).gap i - 1

lemma failures_succ (p : Outcome s) (i : Fin s) :
    failures p i + 1 = (read p).gap i := Nat.sub_add_cancel ((read p).gap_pos _)

lemma start (p : Outcome s) : (read p).E 0 = 0 := first p.property

lemma stop (p : Outcome s) : (read p).E s = s + p.val.1 := terminal p.property

lemma read_eq {p q : Outcome s} (he : failures p = failures q) {i : ℕ} (hi : i ≤ s) :
    (read p).E i = (read q).E i := by
  induction i with
  | zero => rw [start,start]
  | succ i ih =>
    have hh : (read p).gap i = (read q).gap i := by
      have h := congrFun he ⟨i,hi⟩
      exact (failures_succ p ⟨i,hi⟩).symm.trans
        ((congrArg (·+1) h).trans (failures_succ q ⟨i,hi⟩))
    rw [(read p).next,(read q).next,ih (by omega),hh]

theorem failures_injective : Injective (@failures s) := by
  intro p q he
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · have h := read_eq he le_rfl
    rw [stop,stop] at h
    exact Nat.add_left_cancel h
  ext j
  rw [occurs p.property,occurs q.property]
  exact exists_congr fun i => and_congr_right fun hi => by
    change (read p).E i = j ↔ (read q).E i = j
    rw [read_eq he hi.le]

/-- Outside the specified s gaps we extend the list by ones. -/
def ofList (z : Fin s → ℕ) : Schedule :=
  Schedule.ofGaps (fun i => if hi : i < s then z ⟨i,hi⟩ + 1 else 1) (by
    intro i; split <;> omega)

lemma list_zero (z : Fin s → ℕ) : (ofList z).E 0 = 0 := Schedule.ofGaps_start _ _

lemma list_step (z : Fin s → ℕ) (i : Fin s) : (ofList z).gap i = z i + 1 := by
  rw [ofList,Schedule.ofGaps_gap,dite_eq_left i.isLt]

def marks (z : Fin s → ℕ) := (range s).image (ofList z).E

theorem marks_mem (hs : 0 < s) (z : Fin s → ℕ) :
    marks z ∈ words s ((ofList z).E s) := by
  rw [good]
  refine ⟨?_,(card_image_of_injective _ (ofList z).inc.injective).trans (card_range s),
    mem_image.mpr ⟨0,mem_range.mpr hs,list_zero z⟩⟩
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact mem_range.mpr ((ofList z).inc (mem_range.mp hi))

end

end Collatz.GapLaw
