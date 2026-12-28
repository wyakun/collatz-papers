module

public import Histories.Rows

/-! One ternary period. Its positive rows and labels are in bijection, and each label is visible on a single interval of depths. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def rows (n : ℕ) := (range (2*3^n)).filter fun y => y%2 = 1
def active (n : ℕ) := (rows n).filter fun y => 0 < inc n y
lemma mem_rows : y ∈ rows n ↔ y < 2*3^n ∧ y%2 = 1 := by simp [rows]
lemma mem_active : y ∈ active n ↔ y ∈ rows n ∧ 0 < inc n y := mem_filter
def labels (n : ℕ) := (active n).attach.image fun y =>
  (row_exists (mem_rows.mp (mem_active.mp y.property).1).2
    (mem_active.mp y.property).2).choose
def mass (n x : ℕ) := if x ∈ labels n then score n x else 0
def board (n : ℕ) := ∑ y ∈ rows n, inc n y
def fresh (n : ℕ) := labels (n+1) \ labels n
def births (n : ℕ) := ∑ x ∈ fresh n, score (n+1) x
def Permanent (x : ℕ) := ∀ n : ℕ, 0 < n → Win n x


lemma mem_labels' : x ∈ labels n ↔ Win n x ∧ U^[n] x ∈ active n := by
  rw [labels,mem_image]
  constructor
  · rintro ⟨y,_,rfl⟩
    obtain ⟨h,h'⟩ := (row_exists (mem_rows.mp (mem_active.mp y.property).1).2
      (mem_active.mp y.property).2).choose_spec
    exact ⟨h,by rw [h']; exact y.property⟩
  rintro ⟨h,hy⟩
  refine ⟨⟨_,hy⟩,mem_attach _ _,?_⟩
  obtain ⟨h₁,h₂⟩ := (row_exists (mem_rows.mp (mem_active.mp hy).1).2
    (mem_active.mp hy).2).choose_spec
  exact row_unique h₁ h h₂

theorem mem_labels : x ∈ labels n ↔ Win n x ∧ U^[n] x < 2*3^n := by
  rw [mem_labels',mem_active,mem_rows]
  exact and_congr_right fun h => by simp only [odd_iter h.1 n, h.pos,and_true]

lemma active_subset (n : ℕ) : active n ⊆ rows n := filter_subset _ _

theorem reindex (n : ℕ) (g : ℕ → ℝ) :
    ∑ y ∈ active n, g y = ∑ x ∈ labels n, g (U^[n] x) := by
  symm
  apply sum_bij (fun x _ => U^[n] x)
  · exact fun _ hx => (mem_labels'.mp hx).2
  · exact fun _ hx _ hz => row_unique (mem_labels.mp hx).1 (mem_labels.mp hz).1
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := row_exists (mem_rows.mp (mem_active.mp hy).1).2 (mem_active.mp hy).2
    exact ⟨x,mem_labels'.mpr ⟨hx,hy⟩,rfl⟩
  · intros; rfl

theorem board_eq (n : ℕ) : board n = ∑ x ∈ labels n, score n x := by
  calc
    _ = ∑ y ∈ active n, inc n y := by
      rw [board,active,sum_filter]
      apply sum_congr rfl
      intro y hy
      split
      · rfl
      rename_i h
      exact le_antisymm (not_lt.mp h) (inc_nn (mem_rows.mp hy).2 n)
    _ = _ := by
      rw [reindex]
      exact sum_congr rfl fun _ hx => (mem_labels.mp hx).1.score_eq.symm

lemma mass_eq (h : x ∈ labels n) : mass n x = score n x := ite_eq_left h
lemma mass_out (h : x ∉ labels n) : mass n x = 0 := ite_eq_right h

lemma mass_nn (n x : ℕ) : 0 ≤ mass n x := by
  unfold mass; split
  · exact score_nn _ _
  exact le_rfl

lemma mass_le (n x : ℕ) : mass n x ≤ score n x := by
  unfold mass; split
  · exact le_rfl
  exact score_nn _ _

lemma mass_pos : 0 < mass n x ↔ x ∈ labels n := by
  by_cases h : x ∈ labels n
  · rw [mass_eq h]
    exact iff_of_true (score_pos.mpr (mem_labels.mp h).1) h
  simp [mass_out h,h]

lemma orbit_bound (hx : x%2 = 1) (n : ℕ) :
    2^n * (U^[n] x+1) ≤ 3^n * (x+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨_,a,ha,he⟩ := odd_step (odd_iter hx n)
    have h₂ : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0<2) ha
    have h := Nat.mul_le_mul_right (U (U^[n] x)) h₂
    rw [he] at h
    rw [pow_succ,mul_assoc,iterate_succ_apply',pow_succ',mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left 3 ih)
    rw [mul_left_comm 3]
    exact Nat.mul_le_mul_left _ (by omega)

lemma row_of_small (hx : x%2 = 1) (h : x < 2^(n+1)) : U^[n] x < 2*3^n := by
  have hu := (orbit_bound hx n).trans (Nat.mul_le_mul_left (3^n) h)
  rw [pow_succ,show 3^n*(2^n*2)=2^n*(2*3^n) by ring] at hu
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2^n)).mp hu

theorem eventually_mass (x : ℕ) : ∀ᶠ n in atTop, mass n x = score n x := by
  filter_upwards [eventually_ge_atTop x] with n hn
  by_cases h : Win n x
  · exact mass_eq (mem_labels.mpr ⟨h,row_of_small h.1 (by
      have : n+1 < 2^(n+1) := Nat.lt_two_pow_self
      omega)⟩)
  have hh : x ∉ labels n := fun e => h (mem_labels.mp e).1
  rw [mass_out hh,score,ite_eq_right h]

lemma next_in (h : x ∈ labels n) (h' : Win (n+1) x) : x ∈ labels (n+1) := by
  obtain ⟨_,he⟩ := mem_labels.mp h
  have hb := orbit_bound (odd_iter h'.1 n) 1
  rw [iterate_one,pow_one,pow_one] at hb
  apply mem_labels.mpr
  rw [iterate_succ_apply',pow_succ]
  exact ⟨h',by omega⟩

lemma old_decrease (h : x ∈ labels n) : mass (n+1) x ≤ mass n x := by
  rw [mass_eq h]
  exact (mass_le _ _).trans (score_anti (mem_labels.mp h).1.depth 1 x)

lemma fresh_iff (hn : 0 < n) :
    x ∈ fresh n ↔ x ∈ labels (n+1) ∧ 2*3^n ≤ U^[n] x := by
  rw [fresh,Finset.mem_sdiff]
  refine and_congr_right fun h => ?_
  rw [mem_labels, and_iff_right ((mem_labels.mp h).1.prefix hn), not_lt]

lemma win_prefix_le (h : Win m x) (hn : 0 < n) (hm : n ≤ m) : Win n x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact h.prefix hn

lemma eventually_dead (hx : ¬Permanent x) : ∀ᶠ n in atTop, ¬Win n x := by
  unfold Permanent at hx
  push Not at hx
  obtain ⟨k,hk,h⟩ := hx
  filter_upwards [eventually_ge_atTop k] with n hn
  exact fun hw => h (win_prefix_le hw hk hn)

lemma Permanent.odd (hx : Permanent x) : x%2 = 1 := (hx 1 one_pos).1

lemma Permanent.visible (hx : Permanent x) : ∀ᶠ n in atTop, x ∈ labels n := by
  filter_upwards [eventually_mass x,eventually_gt_atTop 0] with n h hn
  rw [← mass_pos,h,score_pos]
  exact hx n hn

end
end Collatz.Histories
