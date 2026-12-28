module

public import Histories.Names

/-! The conventional Collatz statement on all positive integers, its odd-map version and the criterion by permanent starts. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def ordinary (x : ℕ) := if x%2=0 then x/2 else 3*x+1
def ReachesOne (f : ℕ → ℕ) (x : ℕ) := ∃ n : ℕ, f^[n] x = 1
def CollatzConjecture := ∀ x : ℕ, 0 < x → ReachesOne ordinary x
def OddConjecture := ∀ x : ℕ, x%2=1 → ReachesOne U x

variable {f : ℕ → ℕ}

lemma reaches_double (he : ∀ y, f (2*y) = y) (x a : ℕ) :
    f^[a] (2^a*x) = x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc,iterate_succ_apply,he,ih]

lemma remove_twos (he : ∀ y, f (2*y) = y) (h : f^[n] (2^a*x) = 1) :
    ∃ k ≤ n, f^[k] x = 1 := by
  induction a generalizing n with
  | zero => exact ⟨n,le_rfl,by simpa using h⟩
  | succ a ih =>
    rw [pow_succ',mul_assoc] at h
    cases n with
    | zero => rw [iterate_zero_apply] at h; omega
    | succ n =>
      rw [iterate_succ_apply,he] at h
      obtain ⟨k,hk,h⟩ := ih h
      exact ⟨k,by omega,h⟩

lemma accelerated_iff (he : ∀ y, f (2*y) = y)
    (ho : ∀ y, y%2 = 1 → ∃ a : ℕ, f y = 2^a*U y) :
    (∀ x : ℕ, 0 < x → ReachesOne f x) ↔ OddConjecture := by
  constructor
  · intro h x hx
    obtain ⟨n,hn⟩ := h x (nat_pos hx)
    clear h
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      cases n with
      | zero => exact ⟨0,hn⟩
      | succ n =>
        obtain ⟨a,e⟩ := ho x hx
        rw [iterate_succ_apply,e] at hn
        obtain ⟨k,hk,h₁⟩ := remove_twos he hn
        obtain ⟨j,hj⟩ := ih k (by omega) (U x) (odd_part x) h₁
        exact ⟨j+1,by rw [iterate_succ_apply,hj]⟩
  intro h x hx
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hu : x%2=1
    · obtain ⟨n,hn⟩ := h x hu
      clear ih hx
      induction n generalizing x with
      | zero => exact ⟨0,hn⟩
      | succ n ih =>
        obtain ⟨a,ha⟩ := ho x hu
        rw [iterate_succ_apply] at hn
        obtain ⟨j,hj⟩ := ih (U x) (odd_part x) hn
        exact ⟨j+a+1,by rw [iterate_succ_apply,ha,iterate_add_apply,reaches_double he,hj]⟩
    obtain ⟨k,hk⟩ := ih (x/2) (by omega) (by omega)
    have hl : f x = x/2 := by
      calc
        _ = f (2*(x/2)) := congrArg f (by omega)
        _ = _ := he _
    exact ⟨k+1,by rw [iterate_succ_apply,hl,hk]⟩

theorem conventional_iff : CollatzConjecture ↔ OddConjecture := by
  apply accelerated_iff
  · intro y
    simp [ordinary]
  intro y hy
  exact ⟨exponent y,by simp [ordinary,hy,exponent_eq]⟩

theorem shortcut_iff : (∀ x, 0 < x → Hits x 1) ↔ OddConjecture := by
  apply accelerated_iff T_even
  intro y hy
  obtain ⟨_,a,ha,he⟩ := odd_step hy
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ',mul_assoc,← double_T_odd hy] at he
  exact ⟨a,(Nat.eq_of_mul_eq_mul_left (by decide : 0<2) he).symm⟩

lemma Meets.one (h : Meets x 1) : ReachesOne U x := by
  obtain ⟨n,k,he⟩ := h
  exact ⟨n,he.trans (fixed k)⟩

theorem conjecture_iff_permanent :
    CollatzConjecture ↔ ∀ x, Permanent x → x = 1 := by
  rw [conventional_iff]
  constructor
  · intro h x hx
    obtain ⟨n,hn⟩ := h x hx.odd
    exact permanent_hits_one hx hn
  intro h x hx
  obtain ⟨z,hm,hz⟩ := has_permanent hx
  rw [h z hz] at hm
  exact hm.one

theorem failure_iff : ¬ CollatzConjecture ↔ ∃ x, 1 < x ∧ Permanent x := by
  rw [conjecture_iff_permanent]
  constructor
  · intro h
    push Not at h
    obtain ⟨x,hx,h⟩ := h
    have := hx.odd
    exact ⟨x,by omega,hx⟩
  rintro ⟨x,hx,h⟩ he
  exact hx.ne' (he x h)

theorem excess_iff : excess = 0 ↔ CollatzConjecture := by
  constructor
  · intro h
    by_contra he
    obtain ⟨x,hx,hp⟩ := failure_iff.mp he
    have hb := atom_summable.sum_le_tsum ({1,x} : Finset ℕ) (fun _ _ => atom_nn _)
    rw [sum_pair hx.ne,atom_one] at hb
    unfold excess total at h
    linarith only [hb,h,atom_positive.mpr hp]
  intro hc
  have he : total = atom 1 := by
    apply tsum_eq_single
    intro x hx
    exact atom_zero (fun h => hx (conjecture_iff_permanent.mp hc x h))
  rw [excess,he,atom_one,sub_self]

end
end Collatz.Histories
