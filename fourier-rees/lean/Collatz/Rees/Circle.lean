module

public import Collatz.Rees.Raw

/-!
# Enlarging both moduli

The new pair uses one lifting parameter w₀. The construction works
also with either additional modulus equal to one.
-/

@[expose] public section

namespace Collatz.Rees

def liftDigit {a b : ℕ} (co : a.Coprime b) (x : ℕ) :=
  (Nat.chineseRemainder co x 0).val / a

lemma liftDigit_iff {a b x : ℕ} (co : a.Coprime b) (hx : x < a) (t : ℕ) :
    b ∣ x + a*t ↔ t ≡ liftDigit co x [MOD b] := by
  let w := Nat.chineseRemainder co x 0
  have h : w.val % a = x := Eq.trans w.property.1 (Nat.mod_eq_of_lt hx)
  have hi : x + a * liftDigit co x ≡ 0 [MOD b] := by
    have he : x + a * liftDigit co x = w.val := by
      exact (congrArg (· + a * (w.val/a)) h.symm).trans (Nat.mod_add_div w.val a)
    rw [he]
    exact w.property.2
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun e => Nat.ModEq.cancel_left_of_coprime co.symm
      ((e.trans hi.symm).add_left_cancel' _),
    fun e => ((e.mul_left _).add_left _).trans hi⟩

def K (h p : ℕ) := M h * N p

lemma K_pos (h p : ℕ) : 0 < K h p := Nat.mul_pos (M_pos _) (N_pos _)

namespace Schedule

variable (F : Schedule)

def center (s h p : ℕ) :=
  (Nat.chineseRemainder (coprime p h).symm
    (liftDigit (coprime (F.E s) h) (F.n s))
    (liftDigit (coprime p s).symm (F.u s))).val

lemma center_lt (s h p : ℕ) : F.center s h p < K h p :=
  Nat.chineseRemainder_lt_mul _ _ _ (M_pos _).ne' (N_pos _).ne'

theorem center_iff (s h p t : ℕ) :
    M h ∣ F.n s + N (F.E s)*t ∧ N p ∣ F.u s + M s*t ↔
      t ≡ F.center s h p [MOD K h p] := by
  rw [liftDigit_iff (coprime _ _) (F.n_lt _),liftDigit_iff (coprime _ _).symm (F.u_lt _)]
  let w := Nat.chineseRemainder (coprime p h).symm
    (liftDigit (coprime (F.E s) h) (F.n s))
    (liftDigit (coprime p s).symm (F.u s))
  constructor
  · rintro ⟨h1,h2⟩
    exact Nat.chineseRemainder_modEq_unique _ h1 h2
  intro he
  exact ⟨(he.of_dvd (dvd_mul_right _ _)).trans w.property.1,
    (he.of_dvd (dvd_mul_left _ _)).trans w.property.2⟩

def source (s h p : ℕ) := (F.n s + N (F.E s)*F.center s h p) / M h

def target (s h p : ℕ) := (F.u s + M s*F.center s h p) / N p

theorem source_eq (s h p : ℕ) :
    M h * F.source s h p = F.n s + N (F.E s)*F.center s h p :=
  Nat.mul_div_cancel' (((F.center_iff s h p _).mpr Nat.ModEq.rfl).1)

theorem target_eq (s h p : ℕ) :
    N p * F.target s h p = F.u s + M s*F.center s h p :=
  Nat.mul_div_cancel' (((F.center_iff s h p _).mpr Nat.ModEq.rfl).2)

lemma enlarged_bound {x y a b c t : ℕ} (hx : x < a)
    (ht : t < b*c) (hy : b*y = x+a*t) : y < a*c := by
  have ha : 0 < a := (Nat.zero_le _).trans_lt hx
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at ht
  apply (Nat.mul_lt_mul_left hb).mp
  rw [hy,mul_left_comm b a]
  have h := Nat.mul_le_mul_left a (show t+1 ≤ b*c from ht)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem source_lt (s h p : ℕ) : F.source s h p < N (F.E s)*N p :=
  enlarged_bound (F.n_lt _) (F.center_lt s h p) (F.source_eq s h p)

theorem target_lt (s h p : ℕ) : F.target s h p < M s*M h := by
  have hh := F.center_lt s h p
  rw [K,mul_comm] at hh
  exact enlarged_bound (F.u_lt _) hh (F.target_eq s h p)

theorem enlarged_pair (s h p : ℕ) :
    N (F.E s)*N p * F.target s h p = M s*M h * F.source s h p + F.B s := by
  rw [mul_assoc,F.target_eq,mul_assoc (M s),F.source_eq]
  linarith only [F.canonical_pair s]

lemma enlarged_coprime (s h p : ℕ) :
    (N (F.E s)*N p).Coprime (M s*M h) := by
  rw [← N_add,← M_add]
  exact coprime _ _

theorem source_unique (s h p : ℕ) {a : ℕ} (ha : a < N (F.E s)*N p)
    (he : N (F.E s)*N p ∣ M s*M h*a + F.B s) : a = F.source s h p := by
  have h₁ := Nat.modEq_zero_iff_dvd.mpr he
  have h₂ : M s*M h*F.source s h p + F.B s ≡ 0 [MOD N (F.E s)*N p] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨_,(F.enlarged_pair s h p).symm⟩
  exact (Nat.ModEq.cancel_left_of_coprime (F.enlarged_coprime s h p)
    ((h₁.trans h₂.symm).add_right_cancel' _)).eq_of_lt_of_lt ha (F.source_lt _ _ _)

theorem target_unique (s h p : ℕ) {b : ℕ} (hb : b < M s*M h)
    (he : N (F.E s)*N p*b ≡ F.B s [MOD M s*M h]) : b = F.target s h p := by
  have h₂ : N (F.E s)*N p*F.target s h p ≡ F.B s [MOD M s*M h] := by
    rw [F.enlarged_pair]
    simp [Nat.ModEq]
  exact (Nat.ModEq.cancel_left_of_coprime (F.enlarged_coprime s h p).symm
    (he.trans h₂.symm)).eq_of_lt_of_lt hb (F.target_lt _ _ _)

end Schedule

end Collatz.Rees
