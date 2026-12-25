module

public import Collatz.Rees.Local

/-!
# An interval and a simultaneous congruence on the canonical source
-/

@[expose] public section

namespace Collatz.Rees

open Finset Function Fourier

noncomputable section

inductive Side | left | right

namespace Side

def coordinate : Side → Schedule → ℕ → ℝ
  | left, G, s => (G.n s:ℝ)/N (G.E s)
  | right, G, s => (G.u s:ℝ)/M s

def unreduced : Side → Schedule → ℕ → ℝ
  | left, G, s => (G.Z s:ℝ)/N (G.E s)
  | right, G, s => (G.W s:ℝ)/M s

variable (b : Side) (G : Schedule) {s : ℕ}

lemma within (s : ℕ) : 0 ≤ b.coordinate G s ∧ b.coordinate G s < 1 := by
  cases b
  · rw [coordinate,div_lt_one (N_real _)]
    exact ⟨by positivity,by exact_mod_cast G.n_lt s⟩
  rw [coordinate,div_lt_one (M_real _)]
  exact ⟨by positivity,by exact_mod_cast G.u_lt s⟩

lemma displacement (hs : 0 < s) (h : ℕ) :
    |G.Y s h 0 - (G.center s h 0+b.coordinate G s)/K h 0| ≤
      1/((N s:ℝ)*K h 0) := by
  cases b
  · rw [coordinate,← G.X_eq,abs_of_pos (G.compare hs h 0).1]
    exact (G.compare hs h 0).2.le
  rw [coordinate,← G.Y_eq,sub_self,abs_zero]
  positivity

lemma unwrap (s : ℕ) :
    b.unreduced G s = b.coordinate G s + G.carry s := by
  have hp := N_real (G.E s)
  have hm := M_real s
  cases b
  · rw [unreduced,coordinate,G.Z_lift,Nat.cast_add,Nat.cast_mul]
    field_simp
  rw [unreduced,coordinate,G.W_lift,Nat.cast_add,Nat.cast_mul]
  field_simp

end Side

variable {I : Type*} (P : Sample I) (G : I → Schedule)
    {s S h F : ℕ} {R l u : ℝ}

theorem real_bound (hs : 0 < s) (ht : ∀ i ∈ P.labels, (G i).E s = S)
    (hR : 1 ≤ R) (hF : R^3 ≤ (F:ℝ)) (he : P.error (signal G s h 0) F ≤ 1)
    (a : ℕ) (b : Side) (hl : 0 ≤ l) (hu : 0 ≤ u) (hb : l+u ≤ 1)
    (J : ℝ → Prop) (jin : ∀ v, l < v → v < l+u → J v)
    (jout : ∀ v, J v → l ≤ v ∧ v ≤ l+u) :
    |P.prob (fun i => (G i).n s ≡ a [MOD M h] ∧ J (b.coordinate (G i) s)) -
      u/K h 0| ≤ u/K h 0*P.error (signal G s h 0) F +
        4*(1/((N s:ℝ)*K h 0)) + 7/R := by
  obtain ⟨t,hk,ho⟩ := box_exists s S h 0 a 0
  exact slice_bound P (signal G s h 0) (fun i => b.coordinate (G i) s)
    (fun i => (G i).center s h 0) (fun i => (G i).n s ≡ a [MOD M h])
    hR hF he (K_real h 0) hk (by positivity) hl hu hb
    (fun i _ => ⟨(G i).center_lt _ _ _,(b.within _ _).1,(b.within _ _).2,
      b.displacement _ hs h⟩)
    (fun i hi => by simpa [Schedule.event,N,Nat.modEq_one] using ho (G i) (ht i hi)) J jin jout

end

end Collatz.Rees
