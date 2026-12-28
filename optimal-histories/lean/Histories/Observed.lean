module

public import Histories.Names

/-! Finite path intersection and repeated vertices. The transitive closure uses only the labels of the given finite layer. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def edge (n x z : ℕ) : Prop :=
  x ∈ labels n ∧ z ∈ labels n ∧ ∃ a ≤ n, ∃ b ≤ n, U^[a] x = U^[b] z

def group (n x : ℕ) := (labels n).filter fun z => Relation.ReflTransGen (edge n) x z

def lengths (n x : ℕ) := (range (n+1)).filter fun r =>
  ∃ z ∈ group n x, ∃ a, a+r ≤ n ∧ Returns z a r

def minOrZero (S : Finset ℕ) := if h : S.Nonempty then S.min' h else 0
def seen (n x : ℕ) := (minOrZero (group n x), minOrZero (lengths n x))

lemma minOrZero_eq {S : Finset ℕ} (hx : x ∈ S) (h : ∀ z ∈ S, x ≤ z) : minOrZero S = x := by
  rw [minOrZero,dite_eq_left (show S.Nonempty from ⟨x,hx⟩)]
  exact le_antisymm (min'_le _ _ hx) (le_min' _ _ _ h)

lemma group_self (hx : x ∈ labels n) : x ∈ group n x :=
  mem_filter.mpr ⟨hx,.refl⟩

lemma connected_meet (h : Relation.ReflTransGen (edge n) x z) : Meets x z := by
  induction h with
  | refl => exact Meets.refl _
  | tail _ h ih =>
    obtain ⟨_,_,a,_,b,_,e⟩ := h
    exact ih.trans ⟨a,b,e⟩

theorem group_safe (h : z ∈ group n x) : Meets x z := connected_meet (mem_filter.mp h).2

lemma connected (h : z ∈ group n x) : group n x = group n z := by
  have he : Relation.ReflTransGen (edge n) x z := (mem_filter.mp h).2
  have hs : ∀ a b, Relation.ReflTransGen (edge n) a b → Relation.ReflTransGen (edge n) b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨ha,hb,i,hi,j,hj,e⟩ := h
      exact (Relation.ReflTransGen.single ⟨hb,ha,j,hj,i,hi,e.symm⟩).trans ih
  ext u
  simp only [group,mem_filter]
  exact and_congr_right fun _ => ⟨(hs _ _ he).trans,he.trans⟩

lemma eventually_group (hx : Permanent x) (hz : Permanent z) (h : Meets x z) :
    ∀ᶠ n in atTop, z ∈ group n x := by
  obtain ⟨a,b,e⟩ := h
  filter_upwards [hx.visible,hz.visible,eventually_ge_atTop a,eventually_ge_atTop b]
    with n hn hk ha hb
  exact mem_filter.mpr ⟨hk,.single ⟨hn,hk,a,ha,b,hb,e⟩⟩

theorem name_eventual (hx : Permanent x) :
    ∀ᶠ n in atTop, minOrZero (group n x) = name x := by
  have ht : ∀ᶠ n in atTop, ∀ z ∈ range (name x), z ∉ group n x := by
    apply (eventually_all_finset _).mpr
    intro z hz
    by_cases h : Meets x z
    · have hd : ¬Permanent z := fun hp => (mem_range.mp hz).not_ge (name_le hx.odd h hp)
      filter_upwards [eventually_dead hd] with n hn
      exact fun h' => hn (mem_labels.mp (mem_filter.mp h').1).1
    exact Eventually.of_forall fun _ h' => h (group_safe h')
  obtain ⟨hm,hp⟩ := name_spec hx.odd
  filter_upwards [eventually_group hx hp hm,ht] with n hn ht
  exact minOrZero_eq hn fun z hz => le_of_not_gt fun h' => ht z (mem_range.mpr h') hz

lemma observed_length (h : r ∈ lengths n x) :
    period x ∈ lengths n x ∧ period x ≤ r ∧ Cyclic x := by
  obtain ⟨hr,z,hz,a,ha,he⟩ := mem_filter.mp h
  obtain ⟨hp,hle⟩ := he.minimal
  have hm := group_safe hz
  rw [hm.period_eq]
  have h₁ := mem_range.mp hr
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),z,hz,a,by omega,hp⟩,
    hle,he.cyclic.transfer hm.symm⟩

theorem period_eventual (hx : Permanent x) :
    ∀ᶠ n in atTop, minOrZero (lengths n x) = period x := by
  by_cases he : Escapes x
  · apply Eventually.of_forall
    intro n
    have hn : ¬(lengths n x).Nonempty := by
      rintro ⟨r,hr⟩
      exact not_escape_iff.mpr (observed_length hr).2.2 he
    rw [period_zero he,minOrZero,dite_eq_right hn]
  obtain ⟨m,h⟩ := (not_escape_iff.mp he).returns
  filter_upwards [hx.visible,eventually_ge_atTop (m+period x)] with n hn hle
  apply minOrZero_eq
  · exact mem_filter.mpr ⟨mem_range.mpr (by omega),x,group_self hn,m,hle,h⟩
  exact fun _ hr => (observed_length hr).2.1

theorem seen_eventual (x : ℕ) (hx : Permanent x) : ∀ᶠ n in atTop, seen n x = tag x := by
  filter_upwards [name_eventual hx,period_eventual hx] with n h₁ h₂
  rw [seen,tag,h₁,h₂]

end
end Collatz.Histories
