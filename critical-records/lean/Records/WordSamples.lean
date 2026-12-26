module

public import Records.Uniform

/-! Point masses, count slices and independent concatenation of actual parity words. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Groups
open Rees Exchange Exchange.FreeWord Matching Matching.Fibres Conditioning Fourier Fourier.Ordered
open GapLaw (radius radius_pos loss)

variable {m l d s p : ℕ} {i : Cut} {cs : List Cut} {J : MatchingAt} {v B δ : ℝ}

def point (u : Bits m) : Sample (Bits m) where
  labels := {u}
  w := fun _ => 1
  nonneg := fun _ _ => zero_le_one
  mass := by simp

@[simp] lemma point_apply (u : Bits m) (f : Bits m → ℝ) :
    (point u).mean f = f u := by simp [point,Sample.mean]

def slice (u : Bits m) : Sample (Bits m) where
  labels := univ.filter fun w => count w = count u
  w := fun _ => 1/(m.choose (count u):ℝ)
  nonneg := fun _ _ => by positivity
  mass := by
    have h := fixed_one (count_le u)
    rw [fixed,← sum_filter] at h
    rw [sum_div] at h
    exact h

lemma slice_mean (u : Bits m) (f : Bits m → ℝ) :
    (slice u).mean f = fixed (count u) f := by
  rw [fixed,← sum_filter,sum_div]
  simp only [Sample.mean,slice]
  exact sum_congr rfl fun _ _ => by ring

def join (P : Sample (Bits m)) (Q : Sample (Bits d)) : Sample (Bits (m+d)) where
  labels := (P.labels ×ˢ Q.labels).map (Fin.appendEquiv m d).toEmbedding
  w := fun x =>
    let z := (Fin.appendEquiv m d).symm x
    P.w z.1 * Q.w z.2
  nonneg := by
    intro x hx
    obtain ⟨⟨u,v⟩,hv,rfl⟩ := mem_map.mp hx
    simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    exact mul_nonneg (P.nonneg u (mem_product.mp hv).1) (Q.nonneg v (mem_product.mp hv).2)
  mass := by
    rw [sum_map,sum_product]
    simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply,← mul_sum,Q.mass,mul_one,P.mass]

lemma joined (P : Sample (Bits m)) (Q : Sample (Bits d)) (f : Bits (m+d) → ℝ) :
    (join P Q).mean f =
      P.mean fun x => Q.mean fun y => f (Fin.append x y) := by
  unfold Sample.mean
  rw [join,sum_map,sum_product]
  simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply,mul_sum,mul_assoc]
  rfl

lemma interchange {X Y : Type} (P : Sample X) (Q : Sample Y) (f : X → Y → ℝ) :
    P.mean (fun x => Q.mean (f x)) = Q.mean (fun y => P.mean (fun x => f x y)) := by
  simp only [Sample.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma section_bound {X : Type} (P : Sample X) {f h : X → ℝ} {c : ℝ}
    (hf : ∀ x ∈ P.labels, |f x-h x| ≤ c) : |P.mean f - P.mean h| ≤ c := by
  rw [← mean_difference,Sample.mean]
  apply (abs_sum_le_sum_abs _ _).trans
  conv_rhs => rw [← P.mean_const c]
  apply sum_le_sum
  intro x hx
  rw [abs_mul,abs_of_nonneg (P.nonneg x hx)]
  exact mul_le_mul_of_nonneg_left (hf x hx) (P.nonneg x hx)

end Groups

end
end Collatz.B2
