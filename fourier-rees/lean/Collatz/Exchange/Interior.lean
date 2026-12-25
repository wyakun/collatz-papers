module

public import Collatz.Exchange.BlockLaw

/-!
# Placing a local word in a longer word

The offset u counts bits, while a and c count ones. The bit cut is
b = u+d+p. The local power of three uses a+h even when the prefix
contains more ones than the block itself. The result is an exact
rotation, including when the source lies on the cut.
-/

@[expose] public section

namespace Collatz.Exchange.Interior

open Finset Rees Fourier Matching

noncomputable section

def tail (F : Schedule) (a : ℕ) : Schedule where
  E i := F.E (a+i)
  inc := fun _ _ h => F.inc (Nat.add_lt_add_left h a)

theorem split (F : Schedule) (a r : ℕ) :
    F.B (a+r) = M r * F.B a + (tail F a).B r := by
  induction r with
  | zero => simp [M]
  | succ r ih =>
    rw [← Nat.add_assoc,F.B_succ,ih,M_succ,Schedule.B_succ]
    change _ = _ + (3 * (tail F a).B r + N (F.E (a+r)))
    ring

variable {F G : Schedule} {a r c d h u p b n : ℕ}

def exterior (F : Schedule) (a r c : ℕ) :=
  M (c+r) * F.B a + (tail F (a+r)).B c

theorem contribution (pos : ∀ i < r, F.E (a+i) = u + G.E i) (c : ℕ) :
    F.B (a+r+c) = exterior F a r c + N u * M c * G.B r := by
  have H : (tail F a).B r = N u * G.B r := by
    unfold Schedule.B
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    change M _ * N (F.E (a+i)) = _
    rw [pos i (mem_range.mp hi),N_add]
    ring
  rw [split F (a+r) c,split F a r,H,exterior,M_add]
  ring

/-- Solution of 3^n x + C = 0 modulo 2^b for n positive. -/
def residue (n b C : ℕ) := C * z n b % N b

def angle (n b C : ℕ) : ℝ := (residue n b C : ℝ) / N b

theorem residue_spec (hn : 0 < n) (b C : ℕ) :
    M n * residue n b C + C ≡ 0 [MOD N b] := by
  have ht := (z_mod hn b).mul_left C
  rw [mul_zero,mul_add,mul_one,mul_left_comm] at ht
  exact (((Nat.mod_modEq _ _).mul_left (M n)).add_right C).trans ht

theorem angle_congr {C D : ℕ} (hCD : C ≡ D [MOD N b]) (n : ℕ) :
    angle n b C = angle n b D := by
  unfold angle residue
  rw [show C * z n b % N b = D * z n b % N b from hCD.mul_right _]

theorem invisible (n b C q : ℕ) :
    angle n b (C+N b*q) = angle n b C :=
  angle_congr (by simp [Nat.ModEq,Nat.add_mod]) _

lemma rotate_fraction (x y m : ℕ) (hm : 0 < m) :
    Sample.rotate ((x:ℝ)/m) ((y:ℝ)/m) = (((x+y)%m:ℕ):ℝ)/m := by
  have hd : (0:ℝ) < m := by exact_mod_cast hm
  have hs : (((x+y)%m:ℕ):ℝ) + m * (((x+y)/m:ℕ):ℝ) = (x:ℝ)+y := by
    exact_mod_cast Nat.mod_add_div (x+y) m
  have hl : (((x+y)%m:ℕ):ℝ) < m := by exact_mod_cast Nat.mod_lt (x+y) hm
  have hf : ⌊((x:ℝ)+y)/m⌋ = (((x+y)/m:ℕ):ℤ) := by
    rw [Int.floor_eq_iff,Int.cast_natCast,le_div_iff₀ hd,div_lt_iff₀ hd]
    constructor
    · linarith only [hs,Nat.cast_nonneg (α := ℝ) ((x+y)%m)]
    · linarith only [hs,hl]
  rw [Sample.rotate,← add_div,hf,Int.cast_natCast]
  field_simp
  linarith only [hs]

theorem block_residue (hr : 0 < r) (ht : G.E r = d) (a c h u p C : ℕ) :
    residue (a+r+c+h) (u+d+p) (C + N u * M c * G.B r) =
      (N u * G.source r (a+h) p + residue (a+r+c+h) (u+d+p) C) % N (u+d+p) := by
  have hn : 0 < a+r+c+h := by omega
  have ht₁ : M (a+r+c+h) * (N u * G.source r (a+h) p) + N u * M c * G.B r ≡
      0 [MOD N (u+d+p)] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    refine ⟨M c * G.target r (a+h) p,?_⟩
    rw [show a+r+c+h = c+(r+(a+h)) by omega,M_add c,M_add r,
      N_add (u+d) p,N_add u d,← ht]
    calc
      _ = N u * M c * (M r * M (a+h) * G.source r (a+h) p + G.B r) := by ring
      _ = _ := by rw [← G.enlarged_pair]; ring
  have ht₂ := ht₁.add (residue_spec hn (u+d+p) C)
  rw [zero_add,show M (a+r+c+h) * (N u * G.source r (a+h) p) + N u * M c * G.B r +
    (M (a+r+c+h) * residue (a+r+c+h) (u+d+p) C + C) =
    M (a+r+c+h) * (N u * G.source r (a+h) p + residue (a+r+c+h) (u+d+p) C) +
    (C + N u * M c * G.B r) by ring] at ht₂
  have he := Nat.ModEq.cancel_left_of_coprime (coprime _ _)
    (((residue_spec hn _ _).trans ht₂.symm).add_right_cancel' _)
  exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (N_pos _))).symm.trans he

/-- An arbitrary exterior contributes only a fixed translation. -/
theorem block (hr : 0 < r) (ht : G.E r = d) (a c h u p C : ℕ) :
    angle (a+r+c+h) (u+d+p) (C + N u * M c * G.B r) =
      Sample.rotate (G.X r (a+h) p) (angle (a+r+c+h) (u+d+p) C) := by
  have he : G.X r (a+h) p = ((N u * G.source r (a+h) p:ℕ):ℝ) / N (u+d+p) := by
    rw [Schedule.X,ht,N_add (u+d) p,N_add u d]
    push_cast
    have hu := N_real u
    field_simp
  rw [angle,block_residue hr ht,he,angle,rotate_fraction _ _ _ (N_pos _)]

theorem inside (hr : 0 < r) (ht : G.E r = d)
    (pos : ∀ i < r, F.E (a+i) = u + G.E i) (c h p : ℕ) :
    angle (a+r+c+h) (u+d+p) (F.B (a+r+c)) =
      Sample.rotate (G.X r (a+h) p) (angle (a+r+c+h) (u+d+p) (exterior F a r c)) := by
  rw [contribution pos,block hr ht]

end

end Collatz.Exchange.Interior
