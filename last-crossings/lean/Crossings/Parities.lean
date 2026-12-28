module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Bounds.Basic

/-! Shortcut words and last sublevel dates in §§1 and 6. -/
public section
namespace Crossings
open Function

@[expose] def step (x : ℕ) : ℕ := if x % 2 = 0 then x/2 else (3*x+1)/2

@[expose] def word (n x : ℕ) : Fin n → Fin 2 :=
  fun i => ⟨(step^[i.val] x) % 2, Nat.mod_lt _ (by decide)⟩

private theorem step_mod {n x y : ℕ} (h : x ≡ y [MOD 2]) :
    step x ≡ step y [MOD 2^n] ↔ x ≡ y [MOD 2^(n+1)] := by
  change x % 2 = y % 2 at h
  rw [pow_succ', ← Nat.ModEq.mul_left_cancel_iff' (by decide : (2 : ℕ) ≠ 0)]
  by_cases e : x % 2 = 0
  · have ex : 2 * step x = x := by rw [step, ite_eq_left e]; omega
    have ey : 2 * step y = y := by rw [step, ite_eq_left (h.symm.trans e)]; omega
    rw [ex, ey]
  · have ex : 2 * step x = 3*x+1 := by rw [step, ite_eq_right e]; omega
    have ey : 2 * step y = 3*y+1 := by
      rw [step, ite_eq_right (show y % 2 ≠ 0 by omega)]
      omega
    rw [ex, ey]
    constructor
    · intro ha
      have hc : Nat.Coprime (2 * 2^n) 3 := by
        rw [← pow_succ']
        exact Nat.Coprime.pow_left _ (by decide)
      exact Nat.ModEq.cancel_left_of_coprime hc (ha.add_right_cancel' 1)
    · exact fun ha => (ha.mul_left 3).add_right 1

/-- Equal parity prefixes are equivalent to equality modulo the full power of two. -/
theorem word_iff (n x y : ℕ) : word n x = word n y ↔ x ≡ y [MOD 2^n] := by
  induction n generalizing x y with
  | zero =>
    constructor
    · intro _
      simp [Nat.ModEq, Nat.mod_one]
    · intro _
      funext i
      exact Fin.elim0 i
  | succ n ih =>
    have aux (z : ℕ) (i : Fin n) :
        word (n+1) z i.succ = word n (step z) i := by
      apply Fin.ext
      simp [word, Function.iterate_succ_apply]
    constructor
    · intro h
      have he : x ≡ y [MOD 2] := congrArg Fin.val (congrFun h 0)
      apply (step_mod he).mp
      apply (ih _ _).mp
      funext i
      rw [← aux, ← aux, h]
    · intro h
      have he := h.of_dvd (show 2 ∣ 2^(n+1) by rw [pow_succ']; exact dvd_mul_right _ _)
      have hs := (ih _ _).mpr ((step_mod he).mpr h)
      funext i
      refine Fin.cases (Fin.ext he) ?_ i
      intro j
      rw [aux, aux, hs]

/-- Every word has a unique start in [0, 2^n). -/
theorem parity_bijection (n : ℕ) :
    Bijective (fun x : Fin (2^n) => word n x.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    apply Fin.ext
    have he := (word_iff n x.val y.val).mp h
    simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using he
  · simp

/-- Last dates under uniformly bracketed tests, even for nonmonotone data. -/
theorem noisy_crossing {ι : Type*} [LinearOrder ι] {A B C : Set ι}
    (hab : A ⊆ B) (hbc : B ⊆ C) {l j r : ι}
    (hl : IsGreatest A l) (hj : IsGreatest B j) (hr : IsGreatest C r) :
    l ≤ j ∧ j ≤ r := ⟨hj.2 (hab hl.1), hr.2 (hbc hj.1)⟩
/-- Theorem 6.4. After clearing denominators, δ is the absolute
cross-difference of the two input rationals and e is the other
integer factor. A repeated segment forces δ to vanish. -/
theorem periodic_lock (l k δ e : ℕ) (h : 3^k * δ = 2^l * e)
    (hsmall : δ < 2^l) : δ = 0 := by
  have hc : Nat.Coprime (2^l) (3^k) :=
    ((show Nat.Coprime 2 3 by decide).pow_left l).pow_right k
  have hd : 2^l ∣ δ := hc.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_right _ _)
  by_contra hn
  exact (not_le.mpr hsmall) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
end Crossings
