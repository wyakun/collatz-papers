module

public import Collatz.Opportunities.Windows

/-!
# Disjoint windows in one residue class
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

variable {p : ℝ} {d n : ℕ} {f : Score d}

lemma space {x y r : ℕ} (hu : x%d = r) (hv : y%d = r) (he : x < y) :
    x + d ≤ y := by
  have hh : x ≡ y [MOD d] := hu.trans hv.symm
  have := Nat.le_of_dvd (by omega : 0 < y-x) hh.dvd'
  omega

lemma Local.step (hf : Local p f) (s t : ℕ) (T : Finset ℕ) (w z : Bits t)
    (hn : d ≤ n) (he : ∀ x ∈ T, x+d ≤ t) (ht : t ∉ T) :
    pair p (fun u v : Bits n => exp (∑ x ∈ insert t T,
      look f s x (Fin.append w u) (Fin.append z v))) ≤
      exp (∑ x ∈ T, look f s x w z) := by
  have ee (u v : Bits n) :
      exp (∑ x ∈ insert t T, look f s x (Fin.append w u) (Fin.append z v)) =
      exp (∑ x ∈ T, look f s x w z) *
      exp (look f s t (Fin.append w u) (Fin.append z v)) := by
    rw [sum_insert ht,add_comm,Real.exp_add]
    congr 2
    exact sum_congr rfl fun x hx => look_left _ _ _ _ _ _ (he x hx)
  simp_rw [ee]
  rw [pair_mul]
  exact mul_le_of_le_one_right (exp_pos _).le (hf.next s w z hn)

theorem Local.class_bound (hf : Local p f) (hp : Bias p) (s r : ℕ) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t+d ≤ n ∧ t%d = r) :
    pair p (fun w z : Bits n => exp (∑ t ∈ T, look f s t w z)) ≤ 1 := by
  induction T using Finset.induction_on_max generalizing n with
  | empty => simp [pair_const]
  | insert t T ht ih =>
    obtain ⟨hn,hr⟩ := hT t (mem_insert_self _ _)
    have hh : ∀ x ∈ T, x+d ≤ t ∧ x%d = r := by
      intro x hx
      have hu := (hT x (mem_insert_of_mem hx)).2
      exact ⟨space hu hr (ht x hx),hu⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ n)
    rw [pair_append]
    refine le_trans ?_ (ih hh)
    exact pair_mono hp fun w z => hf.step s t T w z (by omega)
      (fun x hx => (hh x hx).1) (fun h => (lt_irrefl _) (ht t h))

end

end Collatz.Opportunities
