module

public import Records.IntegerCode

/-! An internal block of the binary expansion of the starting integer is exactly a half-open residue test. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {S n X b q v : ℕ} {x l u : ℝ}

def half : Sides := ⟨fun i z => z < i.width,fun _ _ _ h => h,fun _ _ h => h.le⟩

lemma half_open (hx : 0 ≤ x) (hx' : x < 1) (hl : 0 ≤ l) (hu : u ≤ 1) :
    Sample.rotate x (-l) < u-l ↔ l ≤ x ∧ x < u := by
  change Int.fract (x + -l) < u-l ↔ _
  by_cases h : l ≤ x
  · rw [Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    constructor
    · intro he; exact ⟨h,by linarith⟩
    intro he; linarith [he.2]
  by_cases h₀ : 1 ≤ l
  · have hn : 0 ≤ Int.fract (x + -l) := Int.fract_nonneg _
    exact iff_of_false (by linarith) fun he => h he.1
  rw [← Int.fract_add_one,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
  exact iff_of_false (by linarith) fun he => h he.1

structure Digit where
  b : ℕ
  q : ℕ
  v : ℕ
  fits : q ≤ b
  valid : v < N q

def Digit.holds (i : Digit) (X : ℕ) :=
  X % N i.b / N (i.b-i.q) = i.v

def Digit.cut (i : Digit) : Cut :=
  ⟨i.b,0,-((i.v:ℝ)/N i.q),1/(N i.q:ℝ)⟩

def digits (ds : List Digit) (X : ℕ) := ∀ i ∈ ds, i.holds X
def width (ds : List Digit) := (ds.map Digit.q).sum

lemma angle_input (hn : 0 < n) (hc : oddCount X S=n) (hb : b ≤ S) :
    Interior.angle n b (num (bits X S)) = ((X%N b:ℕ):ℝ)/N b := by
  have hi : M n * X + num (bits X S) ≡ 0 [MOD N b] := by
    rw [num_bits,M,← hc,← Collatz.affine]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 hb) _)
  have he := Nat.ModEq.cancel_left_of_coprime (coprime b n)
    (((Interior.residue_spec hn _ _).trans hi.symm).add_right_cancel' _)
  have h : Interior.residue n b (num (bits X S)) < N b := Nat.mod_lt _ (N_pos _)
  rw [Interior.angle,← Nat.mod_eq_of_lt h,show _ % N b = X % N b from he]

lemma digit_iff (i : Digit) (X : ℕ) :
    i.holds X ↔ (i.v:ℝ)/N i.q ≤ ((X%N i.b:ℕ):ℝ)/N i.b ∧
      ((X%N i.b:ℕ):ℝ)/N i.b < ((i.v:ℝ)+1)/N i.q := by
  have hp := N_real i.q
  have hd := N_real (i.b-i.q)
  have he : (N i.b:ℝ) = (N (i.b-i.q):ℝ)*N i.q := by
    rw [← Nat.cast_mul,← N_add,Nat.sub_add_cancel i.fits]
  have h₁ : i.holds X ↔ i.v ≤ X % N i.b / N (i.b-i.q) ∧
      X % N i.b / N (i.b-i.q) < i.v+1 := by unfold Digit.holds; omega
  rw [h₁,Nat.le_div_iff_mul_le (N_pos _),Nat.div_lt_iff_lt_mul (N_pos _)]
  let z := X % N i.b
  change i.v * _ ≤ z ∧ z < _ ↔ _ ≤ (z:ℝ)/N i.b ∧ (z:ℝ)/N i.b < _
  rw [he,← div_div]
  rw [div_le_div_iff_of_pos_right hp,div_lt_div_iff_of_pos_right hp,
    le_div_iff₀ hd,div_lt_iff₀ hd]
  exact_mod_cast Iff.rfl

lemma digit_test (i : Digit) (hn : 0 < n) (hc : oddCount X S=n) (hb : i.b ≤ S) :
    half.test i.cut n (num (bits X S)) ↔ i.holds X := by
  change Sample.rotate (Interior.angle (n+0) i.b (num (bits X S))) (-((i.v:ℝ)/N i.q))
    < 1/(N i.q:ℝ) ↔ _
  have hp := N_real i.q
  have hl : 0 ≤ ((X%N i.b:ℕ):ℝ)/N i.b := by positivity
  have hu : ((X%N i.b:ℕ):ℝ)/N i.b < 1 :=
    (div_lt_one (N_real _)).mpr (by exact_mod_cast Nat.mod_lt _ (N_pos _))
  have hv : ((i.v:ℝ)+1)/N i.q ≤ 1 :=
    (div_le_one hp).mpr (by exact_mod_cast Nat.succ_le_of_lt i.valid)
  rw [Nat.add_zero,angle_input hn hc hb,digit_iff,
    show (1:ℝ)/N i.q=((i.v:ℝ)+1)/N i.q-i.v/(N i.q:ℝ) by ring,
    half_open hl hu (by positivity) hv]

lemma digits_test (ds : List Digit) (hn : 0 < n) (hc : oddCount X S=n)
    (hb : ∀ i ∈ ds, i.b ≤ S) :
    tests half (ds.map Digit.cut) n (bits X S) ↔ digits ds X := by
  simp only [tests,digits,List.forall_mem_map]
  exact forall_congr' fun i => forall_congr' fun hi => digit_test i hn hc (hb i hi)

lemma digit_volume (ds : List Digit) : volume (ds.map Digit.cut) = 1/(N (width ds):ℝ) := by
  induction ds with
  | nil => simp [volume,width,N]
  | cons i ds ih =>
    rw [List.map_cons,show volume (i.cut::ds.map Digit.cut) = i.cut.width *
      volume (ds.map Digit.cut) by simp [volume],ih]
    rw [show width (i::ds)=i.q+width ds by simp [width],N_add,Nat.cast_mul]
    change (1:ℝ)/N i.q * _ = _
    ring

end Starts

end
end Collatz.B2
