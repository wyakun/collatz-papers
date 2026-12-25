module

public import Collatz.Rees.Raw
public import Collatz.Rees.Actual

/-!
# The least odd starting point

The class modulo 2^S has two lifts modulo 2^(S+1). The extra bit
makes the endpoint odd, selecting a unique least representative.
-/

@[expose] public section

namespace Collatz.Rees.Schedule

open Function

def fixBit (u : ℕ) := if u%2 = 0 then 1 else 0

def initial (F : Schedule) (s : ℕ) := F.n s + N (F.E s) * fixBit (F.u s)

def final (F : Schedule) (s : ℕ) := F.u s + M s * fixBit (F.u s)

lemma fixBit_lt (u : ℕ) : fixBit u < 2 := by unfold fixBit; split <;> decide

lemma parity_lift (u s t : ℕ) : (u + M s*t)%2 = 1 ↔ t%2 = fixBit u := by
  rw [Nat.add_mod,Nat.mul_mod,M_odd,one_mul,fixBit]
  split <;> omega

variable {F : Schedule} {s x : ℕ}

theorem prescribed_lift (h0 : F.E 0 = 0) (hs : 0 < s) :
    F.Prescribed s x ↔ ∃ t, x = F.n s + N (F.E s) * t ∧ t%2 = fixBit (F.u s) := by
  rw [prescribed_iff h0 hs]
  have hn := F.n_follows s
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨t,rfl⟩ := (hn.lifts (F.n_lt s) x).mp hx
    rw [(hn.lift t).2,F.canonical_end,parity_lift] at he
    exact ⟨t,rfl,he⟩
  rintro ⟨t,rfl,ht⟩
  refine ⟨(hn.lift t).1,?_⟩
  rw [(hn.lift t).2,F.canonical_end,parity_lift]
  exact ht

theorem prescribed_class (h0 : F.E 0 = 0) (hs : 0 < s) :
    F.Prescribed s x ↔ ∃ t, x = F.initial s + N (F.E s+1) * t := by
  rw [prescribed_lift h0 hs]
  constructor
  · rintro ⟨t,rfl,ht⟩
    have hh := Nat.mod_add_div t 2
    rw [ht] at hh
    refine ⟨t/2,?_⟩
    rw [initial,N_succ]
    rw [add_assoc, Nat.mul_assoc,← mul_add,hh]
  rintro ⟨t,rfl⟩
  refine ⟨fixBit (F.u s) + 2*t,?_,?_⟩
  · rw [initial,N_succ]; ring
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (fixBit_lt _)]

theorem initial_lt (F : Schedule) (s : ℕ) : F.initial s < N (F.E s+1) := by
  have hn := F.n_lt s
  rw [initial,fixBit,N_succ]
  split <;> simp only [mul_one,mul_zero] <;> omega

theorem residue (h0 : F.E 0 = 0) (hs : 0 < s) :
    F.Prescribed s x ↔ x ≡ F.initial s [MOD N (F.E s+1)] := by
  rw [prescribed_class h0 hs]
  constructor
  · rintro ⟨t,rfl⟩
    exact Nat.add_mul_mod_self_left _ _ _
  intro h
  have he := Eq.trans h (Nat.mod_eq_of_lt (F.initial_lt s))
  exact ⟨x / N (F.E s+1),by rw [← he,Nat.mod_add_div]⟩

theorem actual_pair (h0 : F.E 0 = 0) (hs : 0 < s) :
    F.Prescribed s (F.initial s) ∧ (∀ x, F.Prescribed s x → F.initial s ≤ x) ∧
    U^[s] (F.initial s) = F.final s := by
  have h := (prescribed_class (x := F.initial s) h0 hs).mpr ⟨0,by simp⟩
  refine ⟨h,?_,?_⟩
  · intro x hx
    obtain ⟨t,rfl⟩ := (prescribed_class h0 hs).mp hx
    exact Nat.le_add_right _ _
  rw [← (h.end_eq h0).2,initial,((F.n_follows s).lift _).2,F.canonical_end]
  rfl

end Collatz.Rees.Schedule
