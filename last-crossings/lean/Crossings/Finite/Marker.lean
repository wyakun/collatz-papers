module
public import Crossings.Finite.PointLaw

/-! Finite elimination with a fixed one-position format.
At the first zero, positions already replaced depend on bounded-cost
moves from earlier observations. The unused variables remain on the
integer witness grid. No multiplication of the original polynomial or
collection of equal monomials is needed. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

variable {ι κ : Type*} {k d M : ℕ} {P : Finset Nat.Primes}
    {C : Format} {B B' : Finset ℂ} {h h' : ℝ}

def coords (p : Point) : Finset ℂ := {(p.n:ℂ),(p.s:ℂ),(p.x:ℂ)}

def augmented (B : Finset ℂ) (d : ℕ) (p : Fin k → Point) (A : Finset (Fin k)) :
    Finset ℂ :=
  B ∪ ((range (d+1)).image (fun n : ℕ => (n:ℂ)) ∪ A.biUnion (coords ∘ p))

theorem augmented_card (B : Finset ℂ) (d : ℕ) (p : Fin k → Point) (A : Finset (Fin k)) :
    (augmented B d p A).card ≤ B.card + (d+1) + 3*k := by
  have c : ∀ q : Point, (coords q).card ≤ 3 := by
    intro q
    unfold coords
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_two) _)
  have h : (A.biUnion (coords ∘ p)).card ≤ 3*k := by
    calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ A, 3 := sum_le_sum fun _ _ => c _
      _ = 3*A.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using A.card_le_univ)
  rw [Nat.add_assoc]
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_range _).le) h)) _)

theorem augmented_eq {p q : Fin k → Point} {A : Finset (Fin k)}
    (e : ∀ i ∈ A, p i = q i) : augmented B d p A = augmented B d q A := by
  have he : A.biUnion (coords ∘ p) = A.biUnion (coords ∘ q) :=
    Finset.biUnion_congr rfl (fun i h => by simp only [comp_apply,e i h])
  rw [augmented,augmented,he]

/-- Fixed slots may be common parameters or coordinates of observations
obtained by a bounded move from a point whose three coordinates are known. -/
def Fixed (B : Finset ℂ) (h : ℝ) (z : ℂ) : Prop :=
  z ∈ B ∨ ∃ p q : Point, coords p ⊆ B ∧ Jump h p q ∧ z ∈ coords q

theorem Fixed.mono {z : ℂ} (e : Fixed B h z) (s : B ⊆ B') (l : h ≤ h') :
    Fixed B' h' z := by
  rcases e with a|⟨p,q,u,v,t⟩
  · exact .inl (s a)
  · exact .inr ⟨p,q,u.trans s,v.mono l,t⟩

def Probe (d M : ℕ) (P : Finset Nat.Primes) (B : Finset ℂ) (h : ℝ)
    (A : κ → ι) (V : κ → ℂ) : Prop :=
  ∃ (T : Test d M P ι) (Y Z : ι → ℂ), T.admits B h ∧ T.value Y = 0 ∧ T.value Z ≠ 0 ∧
    (∀ l, Y (A l) = V l) ∧ (∀ i ∉ Set.range A, Y i = Z i ∧ Fixed B h (Y i))

theorem Probe.mono {A : κ → ι} {V : κ → ℂ} (e : Probe d M P B h A V)
    (s : B ⊆ B') (l : h ≤ h') : Probe d M P B' h' A V := by
  obtain ⟨T,Y,Z,⟨u,v⟩,ev,nz,eq,w⟩ := e
  exact ⟨T,Y,Z,⟨fun i => (u i).trans l,fun i j => (v i j).imp_right fun h => s h⟩,
    ev,nz,eq,fun i hi => ⟨(w i hi).1,(w i hi).2.mono s l⟩⟩

def injectPair (a : Fin k) : Fin 1 ⊕ Fin 1 → Fin k ⊕ Fin k :=
  Sum.elim (fun _ => Sum.inl a) (fun _ => Sum.inr a)

def Mark (k : ℕ) (C : Format) (B : Finset ℂ) (h : ℝ) (p : Point) : Prop :=
  ∃ (a : Fin k) (q : Point), Jump h p q ∧
    (Probe C.d C.M C.P B h (fun _ : Fin 1 => a) (states (fun _ => q)) ∨
     Probe C.d C.M ∅ B h (injectPair a) (pairs (fun _ => q)))

theorem Mark.mono {p : Point} (e : Mark k C B h p)
    (s : B ⊆ B') (l : h ≤ h') : Mark k C B' h' p := by
  obtain ⟨a,q,v,f⟩ := e
  exact ⟨a,q,v.mono l,f.imp (fun g => g.mono s l) (fun g => g.mono s l)⟩

def replaceOn (Y Z : ι → ℂ) (π : ι → Fin k) (A : Finset (Fin k)) (j : ι) : ℂ :=
  if π j ∈ A then Y j else Z j

theorem Test.first_zero (T : Test d M P ι) (Y Z : ι → ℂ) (π : ι → Fin k)
    (h : Fin k → ℝ) (ev : T.value Y = 0) (nz : T.value Z ≠ 0) :
    ∃ (a : Fin k) (A : Finset (Fin k)), a ∉ A ∧ (∀ i ∈ A, h i ≤ h a) ∧
      T.value (replaceOn Y Z π (insert a A)) = 0 ∧ T.value (replaceOn Y Z π A) ≠ 0 := by
  suffices ∀ D : Finset (Fin k), T.value (replaceOn Y Z π D) = 0 →
      ∃ (a : Fin k) (A : Finset (Fin k)), a ∉ A ∧ (∀ i ∈ A, h i ≤ h a) ∧
        T.value (replaceOn Y Z π (insert a A)) = 0 ∧
          T.value (replaceOn Y Z π A) ≠ 0 from
    this univ (by rwa [show replaceOn Y Z π univ = Y by funext i; simp [replaceOn]])
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro e
    obtain hD | hD := D.eq_empty_or_nonempty
    · exfalso
      exact nz (by rwa [hD,show replaceOn Y Z π ∅ = Z by funext i; simp [replaceOn]] at e)
    obtain ⟨a,ha,max⟩ := D.exists_max_image h hD
    by_cases g : T.value (replaceOn Y Z π (D.erase a)) = 0
    · exact ih _ (erase_ssubset ha) g
    · exact ⟨a,D.erase a,notMem_erase _ _,
        fun _ hn => max _ (mem_of_mem_erase hn),by rwa [insert_erase ha],g⟩

theorem Bad.probe [Finite ι] {Y : ι → ℂ} (bad : Bad d M P B h Y)
    (π : ι → Fin k) (A : Fin k → κ → ι)
    (index : ∀ a l, π (A a l) = a)
    (fiber : ∀ i, i ∈ Set.range (A (π i)))
    (V : Point → κ → ℂ)
    (p q : Fin k → Point) (H : Fin k → ℝ)
    (eq : ∀ a l, Y (A a l) = V (q a) l)
    (sub : ∀ i, Y i ∈ coords (q (π i)))
    (jumps : ∀ i, Jump (H i) (p i) (q i)) (le : ∀ i, h ≤ H i) :
    ∃ (a : Fin k) (D : Finset (Fin k)), a ∉ D ∧
      Probe d M P (augmented B d p D) (H a) (A a) (V (q a)) := by
  obtain ⟨T,⟨hc,hb⟩,ev,nz⟩ := bad
  obtain ⟨t,ht⟩ := T.grid_witness nz
  let Z (i : ι) : ℂ := (t i).val
  obtain ⟨a,D,ha,hD,u,v⟩ := T.first_zero Y Z π H ev ht
  have s : B ⊆ augmented B d p D := subset_union_left
  refine ⟨a,D,ha,T,_,_,⟨fun i => (hc i).trans (le a),fun i j =>
    (hb i j).imp_right fun h => s h⟩,u,v,?_,?_⟩
  · intro l
    simp only [replaceOn,index,mem_insert_self,ite_true,eq]
  · intro i hi
    have ne : π i ≠ a := by
      rintro rfl
      exact hi (fiber i)
    by_cases m : π i ∈ D
    · simp only [replaceOn,mem_insert,ne,m,or_true,ite_true,true_and]
      refine Or.inr ⟨p (π i),q (π i),?_,(jumps (π i)).mono (hD _ m),sub i⟩
      intro z hz
      exact mem_union.mpr (Or.inr <| mem_union.mpr <| Or.inr <|
        mem_biUnion.mpr ⟨π i,m,hz⟩)
    · simp only [replaceOn,mem_insert,ne,m,or_false,ite_false,true_and]
      refine Or.inl (mem_union.mpr (Or.inr (mem_union.mpr (Or.inl ?_))))
      exact mem_image.mpr ⟨(t i).val,mem_range.mpr (t i).isLt,rfl⟩

theorem marker_detect {p q : Fin k → Point} {H : Fin k → ℝ}
    (jumps : ∀ i, Jump (H i) (p i) (q i)) (le : ∀ i, h ≤ H i)
    (bad : ¬ Pass C B h q) :
    ∃ (a : Fin k) (D : Finset (Fin k)), a ∉ D ∧
      Mark k C (augmented B C.d p D) (H a) (p a) := by
  unfold Pass at bad
  rw [not_and_or,not_not,not_not] at bad
  rcases bad with b|b
  · obtain ⟨a,D,ha,t⟩ := b.probe id (fun a (_ : Fin 1) => a)
      (fun _ _ => rfl) (fun i => ⟨0,rfl⟩)
      (fun r => states fun _ => r) p q H (fun _ _ => rfl)
      (fun _ => mem_insert_self _ _) jumps le
    exact ⟨a,D,ha,a,q a,jumps a,Or.inl t⟩
  · obtain ⟨a,D,ha,t⟩ := b.probe (Sum.elim id id) injectPair
      (fun _ l => by cases l <;> rfl) (fun i => by
        cases i
        · exact ⟨Sum.inl 0,rfl⟩
        · exact ⟨Sum.inr 0,rfl⟩)
      (fun r => pairs fun _ => r) p q H
      (fun _ l => by cases l <;> rfl)
      (fun i => by cases i <;> simp [pairs,coords]) jumps le
    exact ⟨a,D,ha,a,q a,jumps a,Or.inr t⟩


end Finite
end Crossings
