module
public import Crossings.Parities
public import Crossings.Blocks
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Positivity

/-! Actual shortcut words, their coefficients and the construction in §6. -/
@[expose] public section
namespace Crossings
open Finset Function
abbrev Bits (n : ℕ) := Fin n → Fin 2
def ones {n : ℕ} (w : Bits n) : ℕ := ∑ i, (w i).val
def intercept : (n : ℕ) → Bits n → ℕ
  | 0, _ => 0
  | n+1, w => 3^ones (w ∘ Fin.succ) * (w 0).val + 2*intercept n (w ∘ Fin.succ)

theorem shortcut_step (x : ℕ) :
    2 * step x = 3^(x%2)*x + x%2 := by
  unfold step
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h|h <;> rw [h] <;> simp <;> omega

theorem tail_word (n x : ℕ) : word (n+1) x ∘ Fin.succ = word n (step x) := by
  funext i
  simp [word, iterate_succ_apply]

theorem ones_succ (n x : ℕ) :
    ones (word (n+1) x) = x%2 + ones (word n (step x)) := by
  rw [← tail_word]
  unfold ones
  rw [Fin.sum_univ_succ]
  rfl

theorem affine_word (n x : ℕ) :
    2^n * step^[n] x = 3^ones (word n x) * x + intercept n (word n x) := by
  induction n generalizing x with
  | zero => simp [intercept, ones]
  | succ n ih =>
    rw [iterate_succ_apply, pow_succ', mul_assoc, ih, ones_succ, pow_add,
      intercept, tail_word]
    change 2*(3^_ * step x + _) = _ + (3^_ * (x%2) + _)
    have h := congrArg (fun z => 3^ones (word n (step x)) * z) (shortcut_step x)
    linarith

/-- Uniform upper and lower bounds before taking logarithms. -/
theorem height_sandwich (n x : ℕ) :
    3^ones (word n x) * x ≤ 2^n * step^[n] x ∧
    2^n * (step^[n] x + 1) ≤ 3^ones (word n x) * (x + 2^n) := by
  refine ⟨by rw [affine_word]; omega, ?_⟩
  induction n generalizing x with
  | zero => simp [ones]
  | succ n ih =>
    rw [iterate_succ_apply, pow_succ', mul_assoc, ones_succ, pow_add]
    have h := Nat.mul_le_mul_left 2 (ih (step x))
    refine h.trans ?_
    have aux : 2 * (step x + 2^n) ≤ 3^(x%2) * (x + 2*2^n) := by
      have st := shortcut_step x
      have hp : 0 < 2^n := by positivity
      rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with hx|hx <;>
        rw [hx] at st ⊢ <;> norm_num at st ⊢ <;> omega
    convert Nat.mul_le_mul_left (3^ones (word n (step x))) aux using 1 <;> ring

theorem realize_bits {n : ℕ} (w : Bits n) :
    ∃ x : ℕ, 2^n ≤ x ∧ x < 2^(n+1) ∧ word n x = w := by
  obtain ⟨a,ha⟩ := (parity_bijection n).surjective w
  refine ⟨a.val + 2^n, by omega, by rw [pow_succ]; omega, ?_⟩
  exact ((word_iff _ _ _).mpr (show a.val + 2^n ≡ a.val [MOD 2^n] from
    Nat.add_mod_right _ _)).trans ha

theorem distinct_intercepts {n : ℕ} (u v : Bits n) (same : ones u = ones v)
    (hd : (↑(2^n : ℕ) : ℤ) ∣ (intercept n u : ℤ) - intercept n v) : u = v := by
  obtain ⟨x,_,_,rfl⟩ := realize_bits u
  obtain ⟨y,_,_,rfl⟩ := realize_bits v
  have diff := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
  have h : 3^ones (word n y) * y + intercept n (word n y) ≡
      3^ones (word n y) * x + intercept n (word n x) [MOD 2^n] := by
    rw [← affine_word, ← same, ← affine_word]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have co : Nat.Coprime (2^n) (3^ones (word n y)) :=
    ((show Nat.Coprime 2 3 by decide).pow_left n).pow_right _
  exact (word_iff _ _ _).mpr (Nat.ModEq.cancel_left_of_coprime co
    (diff.add_right_cancel h)).symm

def hole : Colour → ℕ
  | none => 0
  | some false => 1
  | some true => 2

def block (l m : ℕ) (c : Colour) : Bits l := fun i =>
  if i.val < m+1 ∧ i.val ≠ hole c then 1 else 0

theorem hole_le (c : Colour) : hole c ≤ 2 := by
  rcases c with _|b
  · decide
  · cases b <;> decide

theorem block_ones {l m : ℕ} (hm : 2 ≤ m) (hl : m < l) (c : Colour) :
    ones (block l m c) = m := by
  have hc := hole_le c
  have e : ones (block l m c) =
      ∑ i ∈ range l, if i < m+1 ∧ i ≠ hole c then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    unfold ones
    apply sum_congr rfl
    intro i _
    unfold block
    split <;> rfl
  have s : (range l).filter (fun i => i < m+1 ∧ i ≠ hole c) = (range (m+1)).erase (hole c) := by
    ext
    simp only [mem_filter, mem_range, mem_erase]
    omega
  rw [e, sum_boole, s, card_erase_of_mem (mem_range.mpr (show hole c < m+1 by omega)),
    card_range]
  simp

theorem block_injective {l m : ℕ} (hm : 2 ≤ m) (hl : m < l) : Injective (block l m) := by
  intro i j h
  have hc := hole_le i
  have ht : hole i < m+1 := by omega
  have hi : hole i = hole j := by
    by_contra ne
    have a := congrFun h ⟨hole i, by omega⟩
    simp [block, ht, ne] at a
  have hi' : Injective hole := by
    rintro (_|(_|_)) (_|(_|_)) e <;> first | rfl | contradiction
  exact hi' hi

def alphabet {l m : ℕ} (hm : 2 ≤ m) (hl : m < l) : Alphabet where
  A := 3^m
  B := 2^l
  D c := intercept l (block l m c)
  base := by have h := Nat.lt_two_pow_self (n := l); omega
  prime := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  distinguish i j h := block_injective hm hl
    (distinct_intercepts _ _ ((block_ones hm hl i).trans (block_ones hm hl j).symm) h)

/-- One positive starting integer simultaneously realizes every scheduled block. -/
theorem realize_schedule {l m : ℕ} (hm : 2 ≤ m) (hl : m < l) (w : ℕ → Colour) (M : ℕ) :
    ∃ x : ℕ, 2^(l*M) ≤ x ∧ x < 2^(l*M+1) ∧ ∀ j < M,
      word l (step^[l*j] x) = block l m (w j) ∧
      (alphabet hm hl).Follows w 1 (fun i => step^[l*i] x) j := by
  have lp : 0 < l := by omega
  let s : Bits (l*M) := fun i => block l m (w (i.val/l)) ⟨i.val%l, Nat.mod_lt _ lp⟩
  obtain ⟨x,hx,hx',e⟩ := realize_bits s
  refine ⟨x,hx,hx',?_⟩
  intro j hj
  have eq : word l (step^[l*j] x) = block l m (w j) := by
    funext i
    have lt : l*j+i.val < l*M :=
      lt_of_lt_of_le (by rw [Nat.mul_succ]; omega : l*j+i.val < l*(j+1))
        (Nat.mul_le_mul_left l hj)
    have a := congrFun e ⟨l*j+i.val,lt⟩
    simp only [s, Nat.mul_add_div lp, Nat.div_eq_of_lt i.isLt, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt i.isLt, Fin.eta] at a
    apply Fin.ext
    change step^[i.val] (step^[l*j] x) % 2 = _
    rw [← iterate_add_apply, Nat.add_comm i.val]
    exact congrArg Fin.val a
  refine ⟨eq, ?_⟩
  have h := affine_word l (step^[l*j] x)
  rw [eq, block_ones hm hl, ← iterate_add_apply, Nat.add_comm l (l*j), ← Nat.mul_succ] at h
  change (↑(2^l : ℕ) : ℤ) * ↑(step^[l*(j+1)] x) =
    ↑(3^m : ℕ) * (step^[l*j] x : ℕ) + 1 * ↑(intercept l (block l m (w j)))
  rw [one_mul]
  exact_mod_cast h

theorem split_ones (n r x : ℕ) :
    ones (word (n+r) x) = ones (word n x) + ones (word r (step^[n] x)) := by
  induction n generalizing x with
  | zero => rw [zero_add]; simp [ones]
  | succ n ih =>
    rw [Nat.succ_add, ones_succ, ones_succ n, ih, iterate_succ_apply, add_assoc]

theorem ones_le (n x : ℕ) : ones (word n x) ≤ n := by
  induction n generalizing x with
  | zero => simp [ones]
  | succ n ih => rw [ones_succ]; have := ih (step x); omega

theorem aligned_ones {l m M x : ℕ}
    (h : ∀ j < M, ones (word l (step^[l*j] x)) = m) (j : ℕ) (hj : j ≤ M) :
    ones (word (l*j) x) = m*j := by
  induction j with
  | zero => simp [ones]
  | succ j ih => rw [Nat.mul_succ, split_ones, h j hj, ih (by omega), Nat.mul_succ]

/-- Every input in a scheduled integer window, not only the block endpoints. -/
theorem prefix_counts {l m M x : ℕ} (hl : 0 < l)
    (h : ∀ j < M, ones (word l (step^[l*j] x)) = m) (i : ℕ) (hi : i ≤ l*M) :
    ∃ j r u, i = l*j+r ∧ r < l ∧ ones (word i x) = m*j+u ∧ u ≤ r := by
  have hj : i/l ≤ M := by
    have e : i/l ≤ l*M/l := Nat.div_le_div_right hi
    rwa [Nat.mul_div_cancel_left _ hl] at e
  have e := Nat.div_add_mod i l
  refine ⟨i/l, i%l, ones (word (i%l) (step^[l*(i/l)] x)), e.symm, Nat.mod_lt _ hl,
    ?_, ones_le _ _⟩
  exact (congrArg (fun a => ones (word a x)) e.symm).trans
    ((split_ones _ _ _).trans (by rw [aligned_ones h _ hj]))

theorem uniform_profile {x N : ℕ} (lo : 2^N ≤ x) (hi : x < 2^(N+1))
    (i : ℕ) (le : i ≤ N) :
    3^ones (word i x) * 2^N ≤ 2^i * (step^[i] x + 1) ∧
    2^i * (step^[i] x + 1) ≤ 3^ones (word i x) * 2^(N+2) := by
  obtain ⟨l,h⟩ := height_sandwich i x
  refine ⟨(Nat.mul_le_mul_left _ lo).trans (l.trans (Nat.mul_le_mul_left _ (by omega))),
    h.trans (Nat.mul_le_mul_left _ ?_)⟩
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2) le
  rw [pow_succ] at hi
  rw [pow_succ, pow_succ]
  omega

/-- The moving last crossing is a strict suffix minimum. -/
theorem last_iff (f : ℕ → ℝ) (N i : ℕ) (hi : i < N) :
    (∃ a : ℝ, a < f N ∧ IsGreatest {j | j ≤ N ∧ f j ≤ a} i) ↔
    ∀ j, i < j → j ≤ N → f i < f j := by
  constructor
  · rintro ⟨a, _, ha⟩ j hij hj
    exact ha.1.2.trans_lt (lt_of_not_ge fun h => (not_le.mpr hij) (ha.2 ⟨hj,h⟩))
  · intro h
    refine ⟨f i, h _ hi le_rfl, ⟨hi.le,le_rfl⟩, ?_⟩
    intro j hj
    exact le_of_not_gt fun gt => (not_le.mpr (h j gt hj.1)) hj.2

theorem crossing_odd (x N i : ℕ) (hi : i < N) (a : ℕ)
    (h : IsGreatest {j | j ≤ N ∧ step^[j] x + 1 ≤ a} i) :
    step^[i] x % 2 = 1 ∧ a < step^[i+1] x + 1 ∧
      2 * (step^[i+1] x + 1) = 3 * (step^[i] x + 1) := by
  have gt : a < step^[i+1] x + 1 := lt_of_not_ge fun he =>
    (Nat.not_succ_le_self i) (h.2 ⟨hi,he⟩)
  have lt := h.1.2
  rw [iterate_succ_apply'] at gt ⊢
  have hs := shortcut_step (step^[i] x)
  have odd : step^[i] x % 2 = 1 := by
    by_contra ne
    rw [show step^[i] x % 2 = 0 by omega] at hs
    simp at hs
    omega
  rw [odd] at hs
  simp only [pow_one] at hs
  omega

end Crossings
