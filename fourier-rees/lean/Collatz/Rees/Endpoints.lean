module

public import Collatz.Rees.Words

/-!
# Integrality, actual endpoints and lifts

The numerator of the final affine expression is enough to check
the entire word. The endpoint at the least residue lies in [0,3^s).
-/

@[expose] public section

namespace Collatz.Rees.Schedule

open Function

variable {F : Schedule} {s x y k : ℕ}

theorem follows_iff (F : Schedule) (s x : ℕ) :
    F.Follows s x ↔ N (F.E s) ∣ M s * x + F.B s := by
  constructor
  · exact fun h => ⟨_,(h.affine le_rfl).symm⟩
  intro hd
  obtain ⟨a,_,ha⟩ := F.exists_start s
  have hm : M s * a + F.B s ≡ 0 [MOD N (F.E s)] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨_,(ha.affine le_rfl).symm⟩
  have ht := (Nat.modEq_zero_iff_dvd.mpr hd).trans hm.symm
  exact (ha.iff_mod x).mpr
    (Nat.ModEq.cancel_left_of_coprime (coprime _ _) (ht.add_right_cancel' _))

theorem realizes (h : N (F.E s) * y = M s * x + F.B s) :
    F.Follows s x ∧ T^[F.E s] x = y := by
  have hx := (F.follows_iff s x).mpr ⟨y,h.symm⟩
  exact ⟨hx,Nat.eq_of_mul_eq_mul_left (N_pos _) ((hx.affine le_rfl).trans h.symm)⟩

theorem Follows.lift (h : F.Follows s x) (t : ℕ) :
    F.Follows s (x + N (F.E s)*t) ∧
    T^[F.E s] (x + N (F.E s)*t) = T^[F.E s] x + M s * t := by
  apply realizes
  rw [mul_add,h.affine le_rfl]
  ring

lemma suffix (F : Schedule) (hk : k < s) :
    N (F.gap k) * N (F.L s (k+1)) = N (F.L s k) := by
  have h1 : F.E (k+1) ≤ F.E s := F.inc.monotone hk
  have h2 : F.E k ≤ F.E (k+1) := F.inc.monotone (Nat.le_succ k)
  rw [← N_add]
  exact congrArg N (show F.gap k + F.L s (k+1) = F.L s k by
    unfold L gap
    rw [Nat.add_comm,Nat.sub_add_sub_cancel h1 h2])

lemma Follows.prefix_lt (h : F.Follows s x) (hx : x < N (F.E s)) (hk : k ≤ s) :
    T^[F.E k] x < M k * N (F.L s k) := by
  induction k with
  | zero =>
    rw [show M 0 = 1 from rfl,one_mul,← Nat.mul_lt_mul_left (N_pos (F.E 0)),
      h.leading,← F.split s 0 (Nat.zero_le _)]
    exact hx
  | succ k ih =>
    have hprev := ih (by omega)
    rw [← Nat.mul_lt_mul_left (N_pos (F.gap k)),h.gap_value hk,M_succ,
      mul_left_comm (N _),F.suffix hk,mul_right_comm (M k)]
    omega

theorem Follows.end_lt (h : F.Follows s x) (hx : x < N (F.E s)) :
    T^[F.E s] x < M s := by
  simpa [L,N] using h.prefix_lt hx le_rfl

theorem Follows.starts_odd (h : F.Follows s x) (h0 : F.E 0 = 0) (hs : 0 < s) :
    x % 2 = 1 := by
  simpa only [h0,iterate_zero_apply] using h.at_one hs

/-- A start is in the prescribed class precisely when it is a
nonnegative lift of its least residue. -/
theorem Follows.lifts (h : F.Follows s x) (hx : x < N (F.E s)) (a : ℕ) :
    F.Follows s a ↔ ∃ t, a = x + N (F.E s)*t := by
  constructor
  · intro ha
    have he : a % N (F.E s) = x := Eq.trans ((h.iff_mod a).mp ha) (Nat.mod_eq_of_lt hx)
    exact ⟨a / N (F.E s),by rw [← he,Nat.mod_add_div]⟩
  rintro ⟨t,rfl⟩
  exact (h.lift t).1

end Collatz.Rees.Schedule
