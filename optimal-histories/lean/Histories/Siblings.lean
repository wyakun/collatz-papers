module

public import Histories.Transfer

/-! The weighted jumps of children form decreasing pairs. Missing children have weight zero. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def children (n r : ℕ) := (labels (n+1)).filter fun x => parent n x = r
def delta (n x : ℕ) := jump (n+1) (U^[n+1] x)
def weight (n x : ℕ) := 2^lastGap n x * delta n x

lemma mem_children : x ∈ children n r ↔ x ∈ labels (n+1) ∧ parent n x = r := mem_filter

lemma delta_pos (hx : x ∈ labels (n+1)) : 0 < delta n x :=
  (inc_pos_iff (odd_iter (mem_labels.mp hx).1.1 _)).mp (mem_labels.mp hx).1.pos

lemma weight_pos (hx : x ∈ labels (n+1)) : 0 < weight n x :=
  mul_pos (by positivity) (delta_pos hx)

lemma weight_eq (hn : 0 < n) (hx : x ∈ labels (n+1)) :
    2^lastGap n x * table (n+1) (U^[n+1] x) = 3*table n (parent n x)+1 := by
  have h := (mem_labels.mp hx).1
  rw [← h.2.1,bias_succ,← table_period (parent_mod n x),← (h.prefix hn).2.1,up,lastGap]
  field_simp

lemma earlier_legal (hb : b ≤ a ∨ b = a+1 ∧ b%2 = 0) (hl : legal z b) :
    ∀ d, legal z d → b < d+a := by
  rintro d ⟨hd,he⟩
  rcases hb with h|⟨h,hb⟩
  · omega
  by_contra! ht
  have h₂ : 2^b ≡ 1 [MOD 3] := by
    have h₄ : 2^2 ≡ 1 [MOD 3] := by decide
    rw [show b = 2*(b/2) by omega,pow_mul]
    simpa using h₄.pow (b/2)
  have hv : z%3=1 := by
    have he' : 2^b*z%3 = 1*z%3 := h₂.mul_right _
    simpa using he'.symm.trans hl.2
  rw [show d=1 by omega,pow_one] at he
  omega

lemma realize_child (hz : z ∈ rows (n+1)) (hr : r ∈ rows n)
    (hb : 0 < b) (he : 2^b*z ≡ 3*r+1 [MOD 3^(n+1)])
    (ht : 2^b * table (n+1) z = 3*table n r+1) (hj : 0 < jump (n+1) z) :
    ∃ y ∈ children n r, lastGap n y = b ∧ U^[n+1] y = z := by
  obtain ⟨hl,he'⟩ := identify_prev hb he
  obtain ⟨ho,hs⟩ := legal_step hl
  obtain ⟨y,k,g,hk,hp⟩ := table_attains ho n
  have h := hp.snoc (mem_rows.mp hz).2 hb hs
  have ht' : up b (table n (prev z b)) = table (n+1) z := by
    rw [up,table_period he',← ht]
    field_simp
  rw [ht'] at h
  rw [jump,Nat.add_sub_cancel,sub_pos] at hj
  have hkn : k = n := by
    by_contra h'
    exact hj.not_ge (h.le_table (by omega))
  subst k
  have h₁ := (identify hp).1
  obtain ⟨h₂,_,h₃⟩ := identify h
  refine ⟨y,mem_children.mpr ⟨mem_labels.mpr ?_,?_⟩,?_,h₂⟩
  · rw [Win,h₂,h₃,Nat.add_sub_cancel]
    exact ⟨⟨hp.start_odd,rfl,hj⟩,(mem_rows.mp hz).1⟩
  · apply rows_unique (parent_row hp.start_odd _) hr
    apply (parent_mod n y).symm.trans
    rw [h₁]
    exact he'
  rw [lastGap,h₁]
  exact (step_values hs (mem_rows.mp hz).2).2


theorem earlier_child (hn : 0 < n) (hx : x ∈ children n r) (hb : 0 < b)
    (hle : b ≤ lastGap n x ∨ b = lastGap n x+1 ∧ b%2 = 0) :
    ∃ y ∈ children n r, lastGap n y = b ∧ weight n x ≤ weight n y := by
  rw [mem_children] at hx
  obtain ⟨hx,rfl⟩ := hx
  have hw := (mem_labels.mp hx).1
  obtain ⟨z,hz,he⟩ := find_child_row n (parent n x) b
  have hc : 2^b*z ≡ 2^lastGap n x*U^[n+1] x [MOD 3^(n+1)] := by
    apply he.trans
    rw [last_eq,pow_succ']
    exact ((parent_mod n x).symm.mul_left' 3).add_right 1
  have hh {k : ℕ} := scaled_compare (k := k) (odd_iter hw.1 (n+1)) (mem_rows.mp hz).2 hc
    (earlier_legal hle (identify_prev hb he).1)
  have ht := hh (k := n+1) le_rfl
  rw [weight_eq hn hx] at ht
  have he' := le_antisymm ht (table_extend (mem_rows.mp hz).2 hb n he)
  have hwz : weight n x ≤ 2^b*jump (n+1) z := by
    rw [weight,delta,jump,jump,Nat.add_sub_cancel,mul_sub,mul_sub,he',weight_eq hn hx]
    exact sub_le_sub_left (hh (Nat.le_succ _)) _
  have hj := lt_of_lt_of_le (weight_pos hx) hwz
  obtain ⟨y,hy,ha,hyz⟩ := realize_child hz (parent_row hw.1 _) hb he he'
    (pos_of_mul_pos_right hj (by positivity))
  refine ⟨y,hy,ha,?_⟩
  conv_rhs => rw [weight,delta,ha,hyz]
  exact hwz

lemma paired_child (hn : 0 < n) (hx : x ∈ children n r) (hb : b = lastGap n x+1)
    (he : b%2=0) : ∃ y ∈ children n r, lastGap n y = b ∧ weight n x = weight n y := by
  obtain ⟨y,hy,ha,hl⟩ := earlier_child hn hx (show 0 < b by omega) (.inr ⟨hb,he⟩)
  obtain ⟨z,hz,hz',hle⟩ := earlier_child hn hy
    (gap_pos (mem_labels.mp (mem_children.mp hx).1).1.1 n) (.inl (by omega))
  have eq := child_unique (mem_children.mp hz).1 (mem_children.mp hx).1
    ((mem_children.mp hz).2.trans (mem_children.mp hx).2.symm) hz'
  subst z
  exact ⟨y,hy,ha,le_antisymm hl hle⟩

end
end Collatz.Histories
