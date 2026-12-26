module

public import Records.Least
public import Mathlib.Data.Int.CardIntervalMod

/-! Counting an individual binary cylinder in a translated interval. No equidistribution estimate is used. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open Energy
variable {n S m X : ℕ} {t : ℝ}

lemma residue_error {r : ℕ} (hr : 0 < r) (Z Y v : ℕ) :
    |(((Ico Z (Z+Y)).filter (fun X => X ≡ v [MOD r])).card:ℝ) - Y/(r:ℝ)| ≤ 1 := by
  have hr' : 0 < (r:ℚ) := by positivity
  let a := ((Z:ℚ)-v)/r
  let b := (((Z+Y:ℕ):ℚ)-v)/r
  have hd : b-a = (Y:ℚ)/r := by unfold a b; push_cast; ring
  have hab : a ≤ b := by linarith only [hd,show (0:ℚ) ≤ Y/r by positivity]
  have he : ((((Ico Z (Z+Y)).filter (fun X => X ≡ v [MOD r])).card:ℕ):ℤ) =
      ⌈b⌉-⌈a⌉ :=
    (Nat.Ico_filter_modEq_card Z (Z+Y) hr v).trans
      (max_eq_left (sub_nonneg.mpr (Int.ceil_mono hab)))
  have hb : |(((Ico Z (Z+Y)).filter (fun X => X ≡ v [MOD r])).card:ℚ) - Y/(r:ℚ)| ≤ 1 := by
    rw [← Int.cast_natCast,he,Int.cast_sub,abs_le]
    constructor <;> linarith only [hd,Int.le_ceil a,Int.ceil_lt_add_one a,Int.le_ceil b,
      Int.ceil_lt_add_one b]
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hb'
  exact hb'

def extend (x : Bits S) (w : Bits m) : Bits (S+1+m) :=
  Fin.append (Fin.append x (fun _ : Fin 1 => true)) w

lemma read_extended {x : Bits S} {w : Bits m} :
    bits X (S+1+m) = extend x w ↔
    bits X S = x ∧ T^[S] X%2=1 ∧ bits (T (T^[S] X)) m = w := by
  rw [extend,append_bits,iterate_succ_apply']
  constructor
  · intro h
    have hl := congrArg (front (S+1)) h
    rw [front_append,front_append] at hl
    obtain ⟨hh,hu⟩ := read_final hl
    exact ⟨hh,hu,funext fun j => by simpa using congrFun h (Fin.natAdd (S+1) j)⟩
  rintro ⟨rfl,ho,rfl⟩
  rw [final_bit ho]

lemma cylinder_error (Z Y : ℕ) (x : Bits S) (w : Bits m) :
    |(((Ico Z (Z+Y)).filter (fun X => bits X (S+1+m) = extend x w)).card:ℝ) -
      Y/(N (S+1+m):ℝ)| ≤ 1 := by
  obtain ⟨v,hv⟩ := (parity_bijective (S+1+m)).surjective (extend x w)
  have he : ((Ico Z (Z+Y)).filter (fun X => bits X (S+1+m) = extend x w)) =
      (Ico Z (Z+Y)).filter (fun X => X ≡ v.val [MOD N (S+1+m)]) := by
    apply filter_congr
    intro X _
    change bits v.val _ = _ at hv
    rw [← hv,bits_iff]
  rw [he]
  exact residue_error (N_pos _) _ _ _

end Starts

end
end Collatz.B2
