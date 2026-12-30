module

public import CollatzRank.Consequences
public import Mathlib.Data.Nat.PadicValNat

/-! The accelerated odd map is a special case of the two clock inequalities. -/

@[expose] public section
namespace CollatzRank
noncomputable section

def oddStep (x : ℤ) : ℤ := Nat.divMaxPow (3*x+1).toNat 2
def oddGap (x : ℤ) : ℕ := multiplicity 2 (3*x+1).toNat

def oddDate (x : ℤ) : ℕ → ℕ
  | 0 => 0
  | j+1 => oddDate x j + oddGap (oddStep^[j] x)

variable {x : ℤ}

theorem strip_twos (x : ℤ) {t k : ℕ} {y : ℤ} (h : orbit x t = 2^k*y) :
    orbit x (t+k) = y ∧ oddCount x (t+k) = oddCount x t := by
  induction k generalizing t with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    have he : orbit x t % 2 = 0 := by omega
    have hn : orbit x (t+1) = 2^k*y := by rw [orbit,ite_eq_left he]; omega
    rw [show t+(k+1) = t+1+k by omega,(ih hn).1,(ih hn).2,oddCount,ite_eq_left he]
    exact ⟨rfl,rfl⟩

theorem next_odd (hx : 0 < x) {t : ℕ} (ho : orbit x t % 2 ≠ 0) :
    let y := orbit x t
    let g := oddGap y
    0 < g ∧ 2^g*oddStep y = 3*y+1 ∧ oddStep y % 2 ≠ 0 ∧
      orbit x (t+g) = oddStep y ∧ oddCount x (t+g) = oddCount x t + 1 := by
  let y := orbit x t
  have hy : 0 < y := orbit_pos hx t
  have he : (2:ℤ)^oddGap y*oddStep y = 3*y+1 := by
    dsimp [oddGap,oddStep]
    have hh := Nat.pow_multiplicity_mul_divMaxPow 2 (3*y+1).toNat
    have hn : (2:ℤ)^multiplicity 2 (3*y+1).toNat * Nat.divMaxPow (3*y+1).toNat 2 =
        ((3*y+1).toNat:ℤ) := by exact_mod_cast hh
    exact hn.trans (Int.toNat_of_nonneg (by omega))
  have hu : oddStep y % 2 ≠ 0 := by
    have := Nat.not_dvd_divMaxPow (by decide : 1 < 2) (show (3*y+1).toNat ≠ 0 by omega)
    unfold oddStep
    omega
  have hg : 0 < oddGap y := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero,one_mul] at he
    change y % 2 ≠ 0 at ho
    omega
  refine ⟨hg,he,hu,?_⟩
  change orbit x (t+oddGap y) = oddStep y ∧ oddCount x (t+oddGap y) = oddCount x t + 1
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  rw [hk,pow_succ',mul_assoc] at he
  have hf : orbit x (t+1) = 2^k * oddStep y := by
    rw [orbit,ite_eq_right ho]
    change (3*y+1)/2 = _
    omega
  rw [hk,show t+k.succ = t+1+k by omega,(strip_twos x hf).1,(strip_twos x hf).2,
    oddCount,ite_eq_right ho]
  exact ⟨rfl,rfl⟩

theorem odd_visit (hx : 0 < x) (ho : x%2 ≠ 0) (j : ℕ) :
    orbit x (oddDate x j) = oddStep^[j] x ∧
    orbit x (oddDate x j) % 2 ≠ 0 ∧ oddCount x (oddDate x j) = j := by
  induction j with
  | zero => exact ⟨rfl,ho,rfl⟩
  | succ j ih =>
    have hh := next_odd hx ih.2.1
    dsimp only at hh
    rw [ih.1,ih.2.2] at hh
    rw [oddDate,hh.2.2.2.1,Function.iterate_succ_apply']
    exact ⟨rfl,hh.2.2.1,hh.2.2.2.2⟩

theorem odd_clock (hx : 0 < x) (ho : x%2 ≠ 0) (b : ℕ) :
    let t := fun i => oddDate x (b*i)
    t 0 = 0 ∧ ∀ i, t i + b ≤ t (i+1) ∧
      oddCount x (t (i+1)) - oddCount x (t i) = b ∧ orbit x (t i) = oddStep^[b*i] x := by
  have hs (i j : ℕ) : oddDate x i+j ≤ oddDate x (i+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht := next_odd hx (odd_visit hx ho (i+j)).2.1
      dsimp only at ht
      rw [(odd_visit hx ho (i+j)).1] at ht
      rw [show oddDate x (i+j.succ) = oddDate x (i+j) + oddGap (oddStep^[i+j] x) by rfl]
      have := ht.1
      omega
  refine ⟨by simp [oddDate],fun i => ?_⟩
  dsimp only
  rw [Nat.mul_succ,(odd_visit hx ho _).2.2,(odd_visit hx ho _).2.2,
      Nat.add_sub_cancel_left]
  exact ⟨hs _ _,rfl,(odd_visit hx ho _).1⟩

end
end CollatzRank
