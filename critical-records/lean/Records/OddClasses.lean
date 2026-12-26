module

public import Records.GapLaw
public import Collatz.Rees.Least

/-! The positive odd inputs and outputs are complete residue classes. The lift parameter for output and input is the same. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Gaps
open Rees Matching IntegerWindow Starts Fourier

variable {n S X i : ℕ} {w : Bits S} {a b D : ℝ} {F : Schedule}

open Schedule

variable {Y : ℕ}

lemma paired (hz : F.E 0=0) (hn : 0 < n) :
    F.Prescribed n X ∧ U^[n] X = Y ↔
    ∃ j : ℕ, X = F.initial n + N (F.E n+1)*j ∧ Y = F.final n + 2*M n*j := by
  have hi := actual_pair hz hn
  have liftEnd (j : ℕ) (h : F.Prescribed n (F.initial n + N (F.E n+1)*j)) :
      U^[n] (F.initial n + N (F.E n+1)*j) = F.final n + 2*M n*j := by
    apply Nat.eq_of_mul_eq_mul_left (N_pos (F.E n))
    rw [h.pair hz le_rfl,Nat.mul_add (N _),← hi.2.2,hi.1.pair hz le_rfl,N_succ]
    ring
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨j,rfl⟩ := (prescribed_class hz hn).mp h
    exact ⟨j,rfl,liftEnd j h⟩
  rintro ⟨j,rfl,rfl⟩
  have h := (prescribed_class (x := F.initial n + N (F.E n+1)*j) hz hn).mpr ⟨j,rfl⟩
  exact ⟨h,liftEnd j h⟩

theorem starts_iff (hz : F.E 0=0) (hn : 0 < n) :
    F.Prescribed n X ↔ M n * X + F.B n ≡ N (F.E n) [MOD N (F.E n+1)] := by
  have h : F.Prescribed n (F.initial n) := (actual_pair hz hn).1
  have he : M n * F.initial n + F.B n ≡ N (F.E n) [MOD N (F.E n+1)] := by
    have ho := (prescribed_iff hz hn).mp h
    rw [← ho.1.affine le_rfl,N_succ]
    simpa only [mul_one] using
      (show T^[F.E n] (F.initial n) ≡ 1 [MOD 2] from ho.2).mul_left' (N (F.E n))
  rw [residue hz hn]
  exact ⟨fun h => ((h.mul_left _).add_right _).trans he,fun h =>
    Nat.ModEq.cancel_left_of_coprime (coprime _ _) ((h.trans he.symm).add_right_cancel' _)⟩

theorem ends_iff (hz : F.E 0=0) (hn : 0 < n) :
    (∃ X, F.Prescribed n X ∧ U^[n] X = Y) ↔ Y ≡ F.final n [MOD 2*M n] := by
  have ht : F.final n < 2*M n := by
    have := F.u_lt n
    rw [Schedule.final,fixBit]
    split <;> simp only [mul_one,mul_zero] <;> omega
  constructor
  · rintro ⟨X,h⟩
    obtain ⟨j,_,rfl⟩ := (paired hz hn).mp h
    exact Nat.add_mul_mod_self_left _ _ _
  intro h
  have he := Eq.trans h (Nat.mod_eq_of_lt ht)
  refine ⟨_,(paired hz hn).mpr ⟨Y/(2*M n),rfl,?_⟩⟩
  rw [← he,Nat.mod_add_div]

theorem word_class (hn : 0 < n) (hw : marks w ∈ words n S) :
    bits X S = w ∧ T^[S] X%2=1 ↔ M n * X + num w ≡ N S [MOD N (S+1)] := by
  have h := starts_iff (X := X) (first hw) hn
  rw [prescribed_iff (first hw) hn,dates_iff hw,dates_bits,terminal hw,schedule_num hw] at h
  exact h

end Gaps

end
end Collatz.B2
