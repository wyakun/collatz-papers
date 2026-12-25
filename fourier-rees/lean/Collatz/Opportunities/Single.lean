module

public import Collatz.Opportunities.Averaging

/-!
# Bounding small orders with the single frequency one
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Matching Fourier Precision GapLaw

variable {r γ d c p T u : ℝ} {m s R n h q : ℕ} {J : Finset ℕ} {i : Index}

theorem Budget.bounded_order (hb : Budget r γ d c) (hp : Bias p) (hr : r ≤ 1-p)
    (hs : 0 < s+1) (ht : s+1 ≤ m+1) (hm : (m:ℝ)*p=s)
    (hJ : DisjointPairs (m+1) J) (hT : 0 < T) (hi : i ∈ nonzero h q)
    (hw : Brief (m+1) (s+1) h q R i) (hR : 1 < R)
    (he : γ = Fourier.rate (1/(R+1:ℝ))) :
    amplitude hs ht h q i ≤
      T * Matching.charge hs ht J (right (m+1) 0 0 1) δ (c/30) +
      exp (offset c) / T * (4*((s:ℝ)+1)) := by
  have ha := brief_auxiliary hs ht hi hw hR (starts_free m) (fairSample m) mask
  rw [← he] at ha
  apply ha.trans
  have hne : (i.1,i.2) ≠ (0,0) := (mem_erase.mp hi).1
  have hv := hb.tilt hp hr hne hs ht hm hJ
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by positivity)))
  rw [Moment.mul_mean]
  rw [← (fairSample m).mean_const (T * Matching.charge hs ht J (right (m+1) 0 0 1) δ (c/30)),
    ← Sample.mean_add]
  exact Sample.mean_mono _ (fun z _ => young_mean J i.1 i.2 γ c hs ht hT z)

def gap (u : ℝ) := min (1/4) (u/(1+u))

theorem admissible (hu : 0 < u) (hs : 0 < s) (hn : u*((s:ℝ)+1) ≤ n)
    (hm : s+n = m) :
    ∃ p, Bias p ∧ gap u ≤ 1-p ∧ (m:ℝ)*p=s := by
  have ht : 0 < (s:ℝ) := by positivity
  have hv : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have he : (m:ℝ) = s+(n:ℝ) := by exact_mod_cast hm.symm
  have hm' : 0 < (m:ℝ) := by linarith
  refine ⟨(s:ℝ)/m,⟨by positivity,(div_lt_one hm').mpr (by linarith)⟩,?_,
    mul_div_cancel₀ _ hm'.ne'⟩
  apply (min_le_right _ _).trans
  rw [le_sub_comm,div_le_iff₀ hm']
  field_simp
  nlinarith only [hn,hu,he,congrArg (fun t : ℝ => t*u) he]

/-- Only frequency 1 at h = q = 0 is used for all bounded orders. -/
theorem Budget.one (hu : 0 < u) (hb : Budget (gap u) γ d c)
    (hs : 0 < s) (hs' : 1 < s) (hn : u*s ≤ n)
    (hJ : DisjointPairs (s+n) J) (hT : 0 < T) (hi : i ∈ nonzero h q)
    (hw : Brief (s+n) s h q R i) (hR : 1 < R) (he : γ = Fourier.rate (1/(R+1:ℝ))) :
    ‖coeff hs n h q i‖ ≤
      T * Matching.charge hs (Nat.le_add_right s n) J (right (s+n) 0 0 1) δ (c/30) +
      exp (offset c) / T * (4*(s:ℝ)) := by
  have hle := Nat.le_add_right s n
  change amplitude hs hle h q i ≤ T * Matching.charge hs hle J (right (s+n) 0 0 1) δ (c/30) +
    exp (offset c) / T * (4*(s:ℝ))
  generalize hx : s+n = M at hle hJ hw ⊢
  cases s with
  | zero => omega
  | succ s =>
    cases M with
    | zero => omega
    | succ m =>
      rw [Nat.cast_succ] at hn ⊢
      obtain ⟨p,hp,hr,hm⟩ := admissible hu (by omega : 0 < s) hn (by omega : s+n=m)
      exact hb.bounded_order hp hr hs (by omega) hm hJ hT hi hw hR he

end

end Collatz.Opportunities
