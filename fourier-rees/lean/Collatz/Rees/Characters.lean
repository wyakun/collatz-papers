module

public import Collatz.Rees.Phase

/-!
# A raw character and its translated frequency

The value of ζ below is a real lift. Changing it by an integer
does not affect the translation law. The common carry may change
under an exchange and is retained until the exact cancellation.
-/

@[expose] public section

namespace Collatz.Rees

noncomputable section

def frequency (S s h p a b : ℕ) : ℝ :=
  (a:ℝ)*N S/M h + (b:ℝ)*M s/N p

namespace Schedule

variable (F : Schedule)

def phase (s h p a b : ℕ) : ℝ :=
  (a:ℝ)*F.Z s/M h + (b:ℝ)*F.W s/N p

theorem phase_shift (s h p a b : ℕ) :
    F.phase s h p a b + frequency (F.E s) s h p a b *
      ((F.center s h p:ℝ)-F.carry s) =
      (a:ℝ)*F.source s h p + (b:ℝ)*F.target s h p := by
  have h₁ : (M h:ℝ)*F.source s h p =
      (F.Z s:ℝ) + N (F.E s) * ((F.center s h p:ℝ) - F.carry s) := by
    have e := congrArg (fun n : ℕ => (n:ℝ)) (F.source_eq s h p)
    rw [F.Z_lift]
    push_cast at e ⊢
    linarith only [e]
  have h₂ : (N p:ℝ)*F.target s h p =
      (F.W s:ℝ) + M s * ((F.center s h p:ℝ) - F.carry s) := by
    have e := congrArg (fun n : ℕ => (n:ℝ)) (F.target_eq s h p)
    rw [F.W_lift]
    push_cast at e ⊢
    linarith only [e]
  have hp := N_real p
  have hh := M_real h
  let t := (F.center s h p:ℝ) - F.carry s
  calc
    _ = a*((F.Z s:ℝ)+N (F.E s)*t)/M h + b*((F.W s:ℝ)+M s*t)/N p := by
      unfold phase frequency t
      ring
    _ = _ := by
      unfold t
      rw [← h₁,← h₂]
      field_simp

/-- Exact real equality up to an explicitly constructed integer. -/
theorem translate (s h p a b : ℕ) (r d : ℤ)
    (hr : ∃ k : ℤ, r * frequency (F.E s) s h p a b = (d:ℝ) / K h p + k) :
    ∃ z : ℤ, r * F.phase s h p a b =
      -(d:ℝ) * F.Y s h p + d / (K h p:ℝ) * (F.W s / (M s:ℝ)) + z := by
  obtain ⟨k,hk⟩ := hr
  refine ⟨r * (a*(F.source s h p:ℤ) + b*(F.target s h p:ℤ)) -
     k*((F.center s h p:ℤ)-F.carry s),?_⟩
  let t := (F.center s h p:ℝ) - F.carry s
  have h₁ : (d:ℝ)*F.Y s h p =
      (d:ℝ)/K h p * (t + F.W s/(M s:ℝ)) := by
    have hh : t + F.W s/(M s:ℝ) = K h p * F.Y s h p := by
      unfold t
      rw [← F.Y_shift,sub_add_cancel]
    have hp := K_real h p
    rw [hh]
    field_simp
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  calc
    _ = (r:ℝ) * (F.phase s h p a b + frequency (F.E s) s h p a b * t) -
      (r * frequency (F.E s) s h p a b)*t := by ring
    _ = _ := by
      rw [show F.phase s h p a b + frequency (F.E s) s h p a b * t = _
        from F.phase_shift s h p a b,hk,neg_mul,h₁]
      unfold t
      ring

end Schedule

end

end Collatz.Rees
