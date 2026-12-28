module
public import Crossings.Finite.Speed
public import Mathlib.Algebra.Prime.Lemmas
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Tactic.LinearCombination

/-! Deterministic part of the exclusion in §6.3. Two bounded outputs
over a common input force the same first half of the parity word.
The loss from taking the product of two denominators is absorbed in κ. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {x y m n L : ℕ} {κ : ℝ}

theorem remove_small_factor {D z : ℤ} (p : 0 < D) (l : D < 2^n)
    (h : (2:ℤ)^(m+n) ∣ D*z) : (2:ℤ)^m ∣ z := by
  have pr : Prime (2:ℤ) := by simpa using Nat.prime_iff_prime_int.mp Nat.prime_two
  induction n generalizing D with
  | zero => rw [pow_zero] at l; omega
  | succ n ih =>
    by_cases d : 2 ∣ D
    · obtain ⟨b,rfl⟩ := d
      rw [pow_succ'] at l
      rw [← Nat.add_assoc,pow_succ',mul_assoc] at h
      exact ih (D:=b) (by omega) (by omega) ((mul_dvd_mul_iff_left (by norm_num :
        (2:ℤ) ≠ 0)).mp h)
    · exact (pow_dvd_pow (2:ℤ) (Nat.le_add_right m (n+1))).trans
        (pr.pow_dvd_of_dvd_mul_left _ d h)

theorem den_prod_lt {r s : ℚ} (p : 0 < L) (k : κ < Real.log 2 / 4)
    (hr : ratHeight r ≤ κ*L) (hs : ratHeight s ≤ κ*L) :
    (r.den:ℤ)*s.den < 2^(L-L/2) := by
  have den {x : ℚ} (h : ratHeight x ≤ κ*L) : Real.log x.den ≤ κ*L :=
    (Real.log_le_log (by exact_mod_cast x.den_pos) (Nat.cast_le.mpr
      (le_max_right x.num.natAbs x.den))).trans h
  have half : (L:ℝ) ≤ 2*((L-L/2:ℕ):ℝ) := by
    exact_mod_cast (show L ≤ 2*(L-L/2) by omega)
  have u : (r.den:ℝ) * s.den < 2^(L-L/2) := by
    have rp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
    have sp : 0 < (s.den:ℝ) := by exact_mod_cast s.den_pos
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul rp.ne' sp.ne',Real.log_pow]
    have lp : (0:ℝ) < L := by exact_mod_cast p
    linarith [den hr,den hs,mul_lt_mul_of_pos_right k lp,
      mul_le_mul_of_nonneg_left half log_two_pos.le]
  exact_mod_cast u

def Solves {L : ℕ} (w : Bits L) (r s : ℚ) : Prop :=
  (2:ℚ)^L * s = 3^ones w * r + intercept L w

theorem Solves.diff {r s : ℚ} (h : Solves (word L x) r s) :
    (2:ℚ)^L * (step^[L] x - s) = 3^ones (word L x) * (x-r) := by
  have e : (2:ℚ)^L * step^[L] x =
      3^ones (word L x) * x + intercept L (word L x) := by exact_mod_cast affine_word L x
  unfold Solves at h
  rw [mul_sub,e,h,mul_sub]
  ring

theorem common_divides {r s t : ℚ} (u : Solves (word L x) r s)
    (v : Solves (word L y) r t) :
    (2:ℤ)^L ∣ ((s.den:ℤ)*t.den)*((y:ℤ)-x) := by
  let a := ones (word L x)
  let b := ones (word L y)
  have aux :
      (3:ℤ)^(a+b) * (((s.den:ℤ)*t.den)*((y:ℤ)-x)) =
      2^L * (3^a * s.den * ((t.den:ℤ)*step^[L] y - t.num) -
             3^b * t.den * ((s.den:ℤ)*step^[L] x - s.num)) := by
    apply (Int.cast_injective (α:=ℚ))
    push_cast
    have hs := Rat.mul_den_eq_num s
    have ht := Rat.mul_den_eq_num t
    rw [← hs,← ht,pow_add]
    unfold a b
    linear_combination
      ((3:ℚ)^ones (word L y) * s.den * t.den) * u.diff -
      ((3:ℚ)^ones (word L x) * s.den * t.den) * v.diff
  have pr : Prime (2:ℤ) := by simpa using Nat.prime_iff_prime_int.mp Nat.prime_two
  exact pr.pow_dvd_of_dvd_mul_left L
    (show ¬ (2:ℤ) ∣ 3^(a+b) from fun h => (by norm_num : ¬ (2:ℤ) ∣ 3) (pr.dvd_of_dvd_pow h))
    ⟨_,aux⟩

theorem common_prefix {r s t : ℚ} (k : κ < Real.log 2 / 4)
    (hs : ratHeight s ≤ κ*L) (ht : ratHeight t ≤ κ*L)
    (u : Solves (word L x) r s) (v : Solves (word L y) r t) :
    word (L/2) x = word (L/2) y := by
  rcases Nat.eq_zero_or_pos L with rfl|p
  · funext i; exact Fin.elim0 i
  rw [word_iff,Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_ofNat]
  refine remove_small_factor
    (by exact_mod_cast Nat.mul_pos s.den_pos t.den_pos :
      (0:ℤ) < (s.den:ℤ) * t.den) (den_prod_lt p k hs ht) ?_
  rw [Nat.add_sub_of_le (Nat.div_le_self L 2)]
  exact common_divides u v

def candidates (κ : ℝ) (L : ℕ) : Finset ℚ :=
  let m := ⌊Real.exp (κ*L)⌋₊
  ((Finset.Icc (-(m:ℤ)) m) ×ˢ (Finset.Icc 1 m)).image (fun a => (a.1:ℚ)/a.2)

theorem mem_candidates {r : ℚ} (h : ratHeight r ≤ κ*L) : r ∈ candidates κ L := by
  have pos : 0 < (ratSize r:ℝ) := by
    exact_mod_cast r.den_pos.trans_le (le_max_right r.num.natAbs r.den)
  have u := Nat.le_floor ((Real.log_le_iff_le_exp pos).mp h)
  unfold ratSize at u
  obtain ⟨n,d⟩ := max_le_iff.mp u
  apply mem_image.mpr
  refine ⟨(r.num,r.den),mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ⟨r.den_pos,d⟩⟩,
    Rat.num_div_den r⟩
  dsimp
  omega

theorem candidates_card (h : 0 ≤ κ) (L : ℕ) :
    ((candidates κ L).card:ℝ) ≤ 3 * Real.exp (2*κ*L) := by
  unfold candidates
  let m := ⌊Real.exp (κ*L)⌋₊
  let X := Finset.Icc (-(m:ℤ)) m
  let Y := Finset.Icc 1 m
  have x : X.card = 2*m+1 := by rw [Int.card_Icc]; omega
  have y : Y.card = m := by rw [Nat.card_Icc]; omega
  have u : (m:ℝ) ≤ Real.exp (κ*L) := Nat.floor_le (Real.exp_pos _).le
  have e : 1 ≤ Real.exp (κ*L) := Real.one_le_exp_iff.mpr (by positivity)
  refine (Nat.cast_le.mpr (card_image_le (s:=X ×ˢ Y))).trans ?_
  rw [card_product,x,y,show 2*κ*L=κ*L+κ*L by ring,Real.exp_add]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul (by linarith) u (Nat.cast_nonneg _) (by positivity)

/-- A canonical prefix, using a bounded output if one exists. -/
def prefixFor (κ : ℝ) (L : ℕ) (r : ℚ) : Bits (L/2) :=
  if h : ∃ x : ℕ, ∃ s : ℚ, ratHeight s ≤ κ*L ∧ Solves (word L x) r s then
    word (L/2) h.choose
  else fun _ => 0

theorem small_prefix (k : κ < Real.log 2 / 4) (w : Bits L) (h : SmallWord w κ) :
    ∃ r ∈ candidates κ L, ∀ j : Fin (L/2),
      w (j.castLE (Nat.div_le_self _ _)) = prefixFor κ L r j := by
  obtain ⟨x,_,_,rfl⟩ := realize_bits w
  obtain ⟨r,s,hr,hs,eq⟩ := h
  have e : ∃ y : ℕ, ∃ t : ℚ, ratHeight t ≤ κ*L ∧ Solves (word L y) r t :=
    ⟨x,s,hs,eq⟩
  obtain ⟨t,ht,he⟩ := e.choose_spec
  refine ⟨r,mem_candidates hr,?_⟩
  intro j
  unfold prefixFor
  rw [dite_eq_left e]
  exact congrFun (common_prefix k hs ht eq he) j


end Finite
end Crossings
