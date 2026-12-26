module

public import Records.Uniform

/-! At a cut inside an exchanged adjacent pair the cumulative counts agree on each side of the cut. This property is preserved by concatenation. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Matching Matching.Fibres

variable {n m i j : ℕ} {x y : Bits n} {J : MatchingAt} {cs : List Cut}

def moves (x y : Bits n) :=
  ∀ i ≤ n, ones x i = ones y i ∨
    (0 < i ∧ i < n ∧ ones x (i-1) = ones y (i-1) ∧ ones x (i+1) = ones y (i+1))

lemma moves.refl (x : Bits n) : moves x x := fun _ _ => .inl rfl

lemma moves.count_eq (h : moves x y) : count x = count y :=
  (h n le_rfl).resolve_right (fun he => lt_irrefl n he.2.1)

lemma moves.append {u v : Bits m} (h : moves x y) (k : moves u v) :
    moves (Fin.append x u) (Fin.append y v) := by
  intro i hi
  rcases le_or_gt i n with ht|ht
  · rw [ones_append_left _ _ ht,ones_append_left _ _ ht]
    rcases h _ ht with he|⟨h₁,h₂,h₃,h₄⟩
    · exact Or.inl he
    right
    rw [ones_append_left _ _ (by omega),ones_append_left _ _ (by omega),
      ones_append_left _ _ (by omega),ones_append_left _ _ (by omega)]
    exact ⟨h₁,by omega,h₃,h₄⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht.le
  rw [ones_append_right _ _ (by omega),ones_append_right _ _ (by omega),h.count_eq]
  rcases k j (by omega) with he|⟨h₁,h₂,h₃,h₄⟩
  · exact Or.inl (by rw [he])
  right
  rw [show n+j-1=n+(j-1) by omega, Nat.add_assoc,
    ones_append_right _ _ (by omega),ones_append_right _ _ (by omega),
    ones_append_right _ _ (by omega),ones_append_right _ _ (by omega),h.count_eq,h₃,h₄]
  exact ⟨by omega,by omega,rfl,rfl⟩

lemma pad_digit (x : Bits n) (hi : i < n) :
    digit (pad x) (i+1) = (x ⟨i,hi⟩).toNat := by
  have he : i+1 ∈ pad x ↔ x ⟨i,hi⟩ = true := pad_bit x ⟨i,hi⟩
  simp only [digit,he]
  cases x ⟨i,hi⟩ <;> simp

lemma separate {A : Finset ℕ} (ha : DisjointPairs (n+1) A) (hi : i+1 ∈ A) :
    i ∉ A ∧ i+2 ∉ A := by
  constructor
  · intro h
    have := ha.2 i h _ hi (by omega)
    unfold Apart at this
    omega
  intro h
  have := ha.2 _ hi _ h (by omega)
  unfold Apart at this
  omega

lemma sync_count {A : Finset ℕ} (ha : DisjointPairs (n+1) A)
    (he : observed A (pad x) = observed A (pad y)) (hi : i ≤ n) (hn : i ∉ A) :
    ones x i = ones y i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [ones_succ x hi,ones_succ y hi]
      by_cases ht : i ∈ A
      · cases i with
        | zero => exact (Nat.lt_irrefl 0 (ha.1 0 ht).1).elim
        | succ i =>
          have h := congrFun (congrArg Prod.fst he) (i+1)
          simp only [observed,ite_eq_left ht,weight] at h
          rw [pad_digit _ (by omega),pad_digit _ (by omega),pad_digit _ (by omega),
            pad_digit _ (by omega)] at h
          rw [ones_succ x (by omega),ones_succ y (by omega),
            ih i (by omega) (by omega) (separate ha ht).1]
          omega
      have hc : ¬covers A (i+1) := by
        rintro ⟨j,hj,e|e⟩
        · exact hn (e.symm ▸ hj)
        exact ht ((Nat.succ.inj e).symm ▸ hj)
      have h := congrFun (congrArg Prod.snd he) (i+1)
      simp only [observed,ite_eq_right hc] at h
      rw [pad_digit _ (show i<n from hi),pad_digit _ (show i<n from hi)] at h
      rw [ih i (by omega) (by omega) ht,h]

lemma tag_moves (hj : Valid J) (hc : count x = count y) (ht : tag J x = tag J y) :
    moves x y := by
  unfold tag at ht
  rw [← hc] at ht
  have ha := hj n (count x)
  intro i hi
  by_cases hm : i ∈ J n (count x)
  · obtain ⟨h₁,h₂⟩ := ha.1 i hm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁.ne'
    obtain ⟨hp,hq⟩ := separate ha hm
    exact Or.inr ⟨h₁,by omega,sync_count ha ht (by omega) hp,sync_count ha ht (by omega) hq⟩
  exact Or.inl (sync_count ha ht hi hm)

theorem Layout.moves (g : Layout n cs) (hj : Valid J) (h : g.same J x y) : B2.moves x y := by
  induction g with
  | nil => cases (show x=y from h); exact B2.moves.refl _
  | @ext m cs g d ih =>
    obtain ⟨u,v,rfl⟩ := unpack x
    obtain ⟨w,z,rfl⟩ := unpack y
    simp only [Layout.same,joinRel_apply] at h
    rw [h.2]
    exact (ih h.1).append (B2.moves.refl z)
  | @block m cs g d i ih =>
    obtain ⟨u,v,rfl⟩ := unpack x
    obtain ⟨w,z,rfl⟩ := unpack y
    simp only [Layout.same,joinRel_apply] at h
    exact (ih h.1).append (tag_moves hj h.2.1 h.2.2)

end
end Collatz.B2
