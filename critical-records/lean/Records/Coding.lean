module

public import Records.Veto
public import Records.Numerator
public import Collatz.Rees.Actual

/-! The real-valued history table and the actual shortcut words share
the same gain and intercept. Equality at positive depth fixes the input. -/

@[expose] public section

namespace Collatz.B2

open Function Rees Rates

noncomputable section

variable {x y z n d a : ℕ} {g m f : ℝ}

theorem schedule_path {F : Schedule} (h : F.Follows n x)
    (h₀ : F.E 0 = 0) (hx : x%2=1) (he : T^[F.E n] x % 2 = 1)
    {k : ℕ} (hk : k ≤ n) :
    Path x (T^[F.E k] x) k (3^k/(2:ℝ)^(F.E k)) (F.B k/(2:ℝ)^(F.E k)) := by
  induction k with
  | zero => simpa [h₀] using Path.nil x hx
  | succ k ih =>
    have h' := (ih (by omega)).snoc (h.next_odd he hk) (F.gap_pos k) (h.gap_value hk)
    rw [show 3^(k+1)/(2:ℝ)^(F.E (k+1)) = (3^k/2^(F.E k))*scale (F.gap k) by
      rw [F.next,pow_add,pow_succ,scale]; ring,
      show (F.B (k+1):ℝ)/2^(F.E (k+1)) = up (F.gap k) (F.B k/2^(F.E k)) by
        rw [F.next,F.B_succ,N,pow_add,up]
        push_cast
        field_simp]
    exact h'

lemma zeros (a y : ℕ) : T^[a] (2^a*y) = y ∧ oddCount (2^a*y) a = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',Nat.mul_assoc,iterate_succ_apply,T_even,Nat.add_comm a,oddCount_add,
      iterate_one,T_even,ih.2]
    simp [oddCount,ih.1]

lemma single_gap (hx : x%2=1) (ha : 0 < a) (h : 2^a*y=3*x+1) :
    T^[a] x = y ∧ oddCount x a = 1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ',Nat.mul_assoc,← double_T_odd hx] at h
  have ht := (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h).symm
  rw [iterate_succ_apply,Nat.succ_eq_add_one a,Nat.add_comm a,oddCount_add,iterate_one,ht,(zeros a y).2]
  simp [oddCount,hx,(zeros a y).1]

theorem Path.encode (h : Path x y n g m) :
    ∃ d, T^[d] x=y ∧ count (bits x d)=n ∧
      g=3^n/(2:ℝ)^d ∧ m=num (bits x d)/(2:ℝ)^d := by
  suffices ∃ d, T^[d] x=y ∧ oddCount x d=n ∧ g=3^n/(2:ℝ)^d by
    obtain ⟨d,hy,hn,hg⟩ := this
    refine ⟨d,hy,(count_bits x d).trans hn,hg,?_⟩
    have he := Collatz.affine x d
    rw [hy,hn] at he
    have hr : (2:ℝ)^d*y = 3^n*x+offset x d := by exact_mod_cast he
    have hj := h.affine
    rw [hg] at hj
    rw [num_bits]
    field_simp at hj ⊢
    linarith only [hj,hr]
  induction h with
  | nil => exact ⟨0,by simp⟩
  | @snoc z y n a g m p _ ha e ih =>
    obtain ⟨d,hy,hn,hg⟩ := ih
    obtain ⟨ht,hc⟩ := single_gap p.end_odd ha e
    refine ⟨d+a,by rw [Nat.add_comm,iterate_add_apply,hy,ht],
      by rw [oddCount_add,hy,hn,hc],?_⟩
    rw [hg,pow_add,pow_succ,scale]
    ring

lemma odd_num (hx : x%2=1) (hd : 0 < d) : num (bits x d)%2=1 := by
  rw [num_bits]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction d with
  | zero => simp [offset,hx]
  | succ d ih =>
    specialize ih (Nat.succ_pos _)
    change offset x (d+1) % 2 = 1 at ih
    rw [offset,pow_succ]
    split <;> omega

lemma odd_denominator {c e : ℕ} (he : e%2=1)
    (hh : (c:ℝ)/2^a = (e:ℝ)/2^d) : d ≤ a := by
  by_contra! h
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ d from h)
  rw [hb,show a+1+b=a+(b+1) by omega,pow_add,pow_succ] at hh
  field_simp at hh
  have hh' : c*2^b*2 = e := by exact_mod_cast hh
  omega

theorem Path.unique (h : Path x y (n+1) g m) (q : Path z y (n+1) f m) :
    x=z ∧ g=f := by
  obtain ⟨a,_,ha,hg,hm⟩ := h.encode
  obtain ⟨d,_,hd,hf,hm'⟩ := q.encode
  have ho := odd_num h.start_odd (show 0<a by have := count_le (bits x a); omega)
  have hp := odd_num q.start_odd (show 0<d by have := count_le (bits z d); omega)
  have he := hm.symm.trans hm'
  have had := Nat.le_antisymm (odd_denominator ho he.symm) (odd_denominator hp he)
  have hf' : g=f := by rw [hg,hf,had]
  have hx := h.affine.symm.trans q.affine
  rw [← hf'] at hx
  exact ⟨by exact_mod_cast mul_left_cancel₀ h.gain_pos.ne' (add_right_cancel hx),hf'⟩

end
end Collatz.B2
