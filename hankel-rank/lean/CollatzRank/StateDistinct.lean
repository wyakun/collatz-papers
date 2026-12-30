module

public import CollatzRank.TablePeriod

/-! Rational continuations by the two formal branches.
After the first error the reduced denominators double. -/

@[expose] public section
namespace CollatzRank

variable {x : ℤ} {y : ℕ → ℚ}

theorem FormalState.positive (hf : FormalState y) (h : 0 < y 0) (i : ℕ) : 0 < y i := by
  induction i with
  | zero => exact h
  | succ i ih => rcases hf i with e | e <;> linarith

theorem FormalState.wrong_turn (hf : FormalState y) {t : ℕ}
    (he : y t = orbit x t) (h : y (t+1) ≠ orbit x (t+1)) :
    ∃ m : ℤ, Odd m ∧ 2*y (t+1) = m := by
  have h₁ : ¬∃ z : ℤ, y (t+1) = z := by
    rintro ⟨z,hz⟩
    have hw := hf t
    rw [he,hz] at hw
    have hv : 2*z = orbit x t ∨ 2*z = 3*orbit x t+1 := by exact_mod_cast hw
    have ho : z = orbit x (t+1) := by rw [orbit]; split <;> omega
    exact h (hz.trans (by rw [ho]))
  obtain ⟨m,hm⟩ : ∃ m : ℤ, 2*y (t+1) = m := by
    rcases hf t with h₂ | h₂
    · exact ⟨orbit x t, h₂.trans he⟩
    · exact ⟨3*orbit x t+1, by rw [h₂,he];push_cast;rfl⟩
  refine ⟨m,?_,hm⟩
  by_contra hn
  have he' : m = 2*(m/2) := by
    unfold Odd at hn
    push Not at hn
    have := hn (m/2)
    omega
  apply h₁
  refine ⟨m/2,?_⟩
  rw [he',Int.cast_mul,Int.cast_ofNat] at hm
  linarith

theorem FormalState.odd_numerator (hf : FormalState y) {i d : ℕ} (hd : 0 < d)
    {m : ℤ} (hm : Odd m) (he : 2^d*y i = m) (j : ℕ) :
    ∃ n : ℤ, Odd n ∧ 2^(d+j)*y (i+j) = n := by
  induction j with
  | zero => exact ⟨m,hm,he⟩
  | succ j ih =>
    obtain ⟨n,hn,he'⟩ := ih
    rw [← Nat.add_assoc i,← Nat.add_assoc d,pow_succ,mul_assoc]
    rcases hf (i+j) with h | h
    · exact ⟨n,hn,by rw [h,he']⟩
    · refine ⟨3*n+2^(d+j),?_,?_⟩
      · obtain ⟨a,ha⟩ := hn
        obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show d+j ≠ 0 by omega)
        rw [hb,pow_succ]
        exact ⟨3*a+1+2^b,by omega⟩
      · push_cast
        rw [h]
        linear_combination 3*he'

theorem FormalState.no_later_return (hf : FormalState y) {i d : ℕ} (hd : 0 < d)
    {m : ℤ} (hm : Odd m) (he : 2^d*y i = m) {p : ℕ} (hp : 0 < p) :
    y (i+p) ≠ y i := by
  intro h
  obtain ⟨n,hn,h'⟩ := hf.odd_numerator hd hm he p
  rw [h,add_comm d,pow_add,mul_assoc,he] at h'
  have h'' : (2:ℤ)^p*m = n := by exact_mod_cast h'
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [pow_succ',mul_assoc] at h''
  omega

/-- A mistake leaves no later equal pair. Thus the existence of equal
values arbitrarily far out proves agreement at every index. -/
theorem FormalState.real_of_returns (hf : FormalState y) (hx : y 0 = x)
    (hr : ∀ t : ℕ, ∃ s p, t ≤ s ∧ 0 < p ∧ y (s+p) = y s) :
    y = (fun j => (orbit x j:ℚ)) := by
  funext j
  induction j with
  | zero => exact hx
  | succ j ih =>
    by_contra hn
    obtain ⟨m,hm,he⟩ := hf.wrong_turn ih hn
    obtain ⟨s,p,hs,hp,heq⟩ := hr (j+1)
    have hu : 2^1 * y (j+1) = m := by simpa using he
    obtain ⟨n,hn',hv⟩ := hf.odd_numerator (by decide) hm hu (s-(j+1))
    rw [Nat.add_sub_of_le hs] at hv
    exact hf.no_later_return (by omega) hn' hv hp heq

end CollatzRank
