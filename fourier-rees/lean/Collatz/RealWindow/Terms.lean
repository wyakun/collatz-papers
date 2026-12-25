module

public import Collatz.RealWindow.Probability

/-!
# Disjointness of the first crossing events
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

open Opportunities (crop)

variable {N : ℕ} {p z : ℝ} {P R : Point} {x : Bits N}

lemma Event.unique (h : Event z P x) (h' : Event z R x) : P = R := by
  have he : P.1 = R.1 := by
    rcases lt_trichotomy P.1 R.1 with h₁|h₁|h₁
    · exact ((h'.2.2 _ h₁).not_gt h.2.1).elim
    · exact h₁
    exact ((h.2.2 _ h₁).not_gt h'.2.1).elim
  refine Prod.ext he ?_
  rw [← h.1,← h'.1,he]

def first (z : ℝ) (P : Point) (w : Bits (2*P.1)) : ℝ :=
  if Barrier.crossing A B z P.1 P.2 w then 1 else 0

lemma hit_prefix (x : Bits N) (h : 2*P.1 ≤ N) :
    hit z P x = first z P (crop (2*P.1) x 0) := by
  rw [hit,first]
  exact if_congr (event_initial z P x h) rfl rfl

lemma hit_mean (h : 2*P.1 ≤ N) :
    E p (fun x : Bits N => hit z P x) = cross p z P := by
  simp only [hit_prefix _ h,crop_mean h]
  rfl

lemma hit_sum (S : Finset Point) (z : ℝ) (x : Bits N) :
    ∑ P ∈ S, hit z P x ≤ 1 := by
  by_cases he : ∃ P ∈ S, Event z P x
  · obtain ⟨P,hP,hx⟩ := he
    rw [sum_eq_single_of_mem P hP (fun i _ hi =>
      show hit z i x = 0 from ite_eq_right (fun (h : Event z i x) => hi (h.unique hx)))]
    simp [hit,hx]
  push Not at he
  rw [sum_eq_zero (fun P hP => show hit z P x = 0 from ite_eq_right (he P hP))]
  norm_num

end

end Collatz.RealWindow
