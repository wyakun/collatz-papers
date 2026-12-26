module

public import Records.History
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.ModEq

/-! The actual finite Bellman table, including dominance over histories
with arbitrary (untruncated) gaps. -/

@[expose] public section

namespace Collatz.B2

open Finset

noncomputable section

def prev (y a : ℕ) := (2^a*y-1)/3

def legal (y a : ℕ) := 0 < a ∧ 2^a*y%3=1

open Classical in
def entry (H : ℕ → ℝ) (y a : ℕ) :=
  if legal y a then up a (H (prev y a)) else 0

def table : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, y => (range (n+4)).sup' (nonempty_range_iff.mpr (by omega))
      (entry (table n) y)

variable {x y z n k a : ℕ} {g m t : ℝ}

theorem legal_step (h : legal y a) :
    prev y a % 2 = 1 ∧ 2^a*y = 3*prev y a+1 := by
  obtain ⟨ha,h⟩ := h
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  unfold prev
  rw [pow_succ,mul_comm (2^b),mul_assoc] at h ⊢
  omega

lemma step_legal (ha : 0 < a) (he : 2^a*y=3*z+1) :
    legal y a ∧ prev y a = z := by
  unfold legal prev
  rw [he]
  omega

lemma unit_end (he : 2^a*y=3*z+1) : y%3≠0 := by
  intro h
  have hu : 2^a*y%3=0 := by rw [Nat.mul_mod,h]; simp
  omega

lemma short_step (h : y%3 ≠ 0) : legal y 1 ∨ legal y 2 := by
  unfold legal
  norm_num
  omega

lemma entry_le (h : a ≤ n+3) (y : ℕ) :
    entry (table n) y a ≤ table (n+1) y := by
  rw [table]
  exact le_sup' (f := entry (table n) y) (mem_range.mpr (by omega))

lemma table_nn (n y : ℕ) : 0 ≤ table n y := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    simpa [entry,legal] using entry_le (n := n) (Nat.zero_le _) y

theorem table_floor (n : ℕ) (h : y%3 ≠ 0) : 1/4 ≤ table (n+1) y := by
  rcases short_step h with h|h
  · apply le_trans _ (entry_le (n := n) (a := 1) (by omega) y)
    rw [entry,ite_eq_left h,up]
    linarith [table_nn n (prev y 1)]
  apply le_trans _ (entry_le (n := n) (a := 2) (by omega) y)
  rw [entry,ite_eq_left h,up]
  linarith [table_nn n (prev y 2)]

theorem table_attains (hy : y%2=1) (n : ℕ) :
    ∃ x k g, k ≤ n ∧ Path x y k g (table n y) := by
  induction n generalizing y with
  | zero => exact ⟨y,0,1,le_rfl,.nil _ hy⟩
  | succ n ih =>
    obtain ⟨a,_,he⟩ := exists_mem_eq_sup'
      (s := range (n+4)) (nonempty_range_iff.mpr (by omega)) (entry (table n) y)
    rw [table,he,entry]
    split
    · rename_i h
      obtain ⟨hp,hx⟩ := legal_step h
      obtain ⟨x,k,g,hk,ht⟩ := ih hp
      exact ⟨x,k+1,g*scale a,by omega,ht.snoc hy h.1 hx⟩
    exact ⟨y,0,1,by omega,.nil _ hy⟩

lemma big_gap (h : Path x z k g m) (hk : k ≤ n) (ha : n+4 ≤ a) :
    up a m < 1/4 := by
  have hm : m ≤ (2:ℝ)^n - 1 := by
    apply h.intercept.2.trans
    apply sub_le_sub_right
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2)
      (by norm_num : (3:ℝ)/2≤2) k).trans (pow_le_pow_right₀ (by norm_num) hk)
  have h₂ := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ha
  rw [pow_add] at h₂
  rw [up,div_lt_iff₀ (by positivity)]
  linarith only [hm,h₂,show (0:ℝ) < 2^n by positivity]

theorem Path.le_table (h : Path x y k g m) (hk : k ≤ n) : m ≤ table n y := by
  induction h generalizing n with
  | nil => exact table_nn _ _
  | @snoc z y k a g m prevPath _ ha e ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases ht : a ≤ n+3
      · obtain ⟨hl,hz⟩ := step_legal ha e
        apply le_trans _ (entry_le ht y)
        rw [entry,ite_eq_left hl,hz]
        exact up_mono _ (ih (by omega))
      exact (big_gap prevPath (n := n) (by omega) (by omega)).le.trans
        (table_floor n (unit_end e))

/-- Exact table formulation, including the strict increase at margin zero. -/
def Record (n y : ℕ) (g m t : ℝ) :=
  m = table n y ∧ table (n-1) y < m ∧ t*g ≤ m-table (n-1) y

theorem record_iff (h : Path x y (n+1) g m) :
    Record (n+1) y g m t ↔ Wins y (n+1) g m t := by
  simp only [Record,Nat.add_sub_cancel]
  constructor
  · rintro ⟨he,hlt,ht⟩ z k f b hp (⟨hk,hb⟩ | ⟨hk,hb⟩)
    · have := hp.le_table (show k ≤ n by omega)
      rcases hb with h₁|h₁ <;> linarith
    have := hp.le_table hk.le
    linarith
  intro hw
  obtain ⟨z,k,f,hk,hp⟩ := table_attains h.end_odd (n+1)
  obtain ⟨z',k',f',hk',hp'⟩ := table_attains h.end_odd n
  refine ⟨le_antisymm (h.le_table le_rfl) (le_of_not_gt ?_),lt_of_not_ge ?_,?_⟩
  · intro hh
    exact hw hp (if h₀ : k = n+1 then Or.inr ⟨h₀,hh⟩ else
      Or.inl ⟨by omega,Or.inl hh.le⟩)
  · exact fun hh => hw hp' (Or.inl ⟨by omega,Or.inl hh⟩)
  by_contra! hn
  exact hw hp' (Or.inl ⟨by omega,Or.inr (by linarith)⟩)

theorem record_floor (h : Path x y (n+1) g m) (hr : Record (n+1) y g m t) :
    1/4 ≤ m := by
  rw [hr.1]
  apply table_floor
  cases h with
  | snoc _ _ _ e => exact unit_end e

theorem margin_le (h : Path x y (n+1) g m) :
    m - table n y ≤ g/3 := by
  obtain ⟨z,f,hp⟩ := h.drop_first
  linarith only [hp.le_table le_rfl]

end
end Collatz.B2
