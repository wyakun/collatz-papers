module

public import Collatz.Rees.Arcs

/-!
# Fixed-total congruences with a finite Fourier error
-/

@[expose] public section

namespace Collatz.Rees

open Finset Function Fourier

noncomputable section

variable {I : Type*} (P : Sample I) (G : I → Schedule)
    {s S h p F : ℕ} {R : ℝ}

def signal (G : I → Schedule) (s h p : ℕ) (i : I) := (G i).Y s h p

def boxError (P : Sample I) (G : I → Schedule) (s h p F : ℕ) (R : ℝ) :=
  1/(K h p:ℝ) * P.error (signal G s h p) F + 7/R

/-- All coefficients in the low-frequency sum are from the Y coordinate. -/
theorem canonical_bound (ht : ∀ i ∈ P.labels, (G i).E s = S)
    (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ)) (he : P.error (signal G s h p) F ≤ 1) (a b : ℕ) :
    |P.prob (fun i => (G i).event s h p a b) - 1/(K h p:ℝ)| ≤
      boxError P G s h p F R := by
  obtain ⟨t,hk,ho⟩ := box_exists s S h p a b
  have hb : (t:ℝ)/K h p + 1/K h p ≤ 1 := by
    rw [← add_div,div_le_one (K_real _ _)]
    exact_mod_cast (show t+1 ≤ K h p from hk)
  have hx (i : I) (_hi : i ∈ P.labels) :
      0 ≤ signal G s h p i ∧ signal G s h p i ≤ 1 ∧
      |signal G s h p i - signal G s h p i| ≤ 0 :=
    ⟨((G i).Y_mem _ _ _).1,((G i).Y_mem _ _ _).2.le,by simp⟩
  unfold boxError
  simpa only [mul_zero,add_zero] using P.interval_bound (signal G s h p)
    (fun i => (G i).event s h p a b) hR hF he (le_refl 0) (by positivity)
    (by positivity) hb (signal G s h p) hx
    (fun i hi hl hr => (ho (G i) (ht i hi)).mpr
      (((G i).Y_box _ _ _ _).mpr ⟨hl.le,hr⟩)) (by
        intro i hi hit
        have hc := ((G i).Y_box _ _ _ _).mp ((ho (G i) (ht i hi)).mp hit)
        exact ⟨hc.1,hc.2.le⟩)

end

end Collatz.Rees
