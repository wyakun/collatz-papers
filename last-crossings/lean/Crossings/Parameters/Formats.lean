module
public import Crossings.Parameters.Components

/-! Countable formats for coefficients with an arbitrary countable list of parameters. -/
@[expose] public section
noncomputable section
namespace Crossings.Parameters
open Filter Set Arithmetic

open scoped Topology
variable {U : Ultrafilter ℕ}


variable {A : Type*} [Field A] {H : Subfield (Ultra U A)}

def Stable (H : Subfield (Ultra U A)) (T : Set A) : Prop :=
  ∀ f : ℕ → A, (∀ᶠ n in (U : Filter ℕ), f n ∈ T) → seq U f ∈ H

namespace Stable
variable {S T : Set A}

theorem of_singleton {a : A} (h : const U _ a ∈ H) : Stable H {a} := by
  intro f hf
  rw [show seq U f = const U _ a from (seq_eq (g := fun _ => a)).mpr hf]
  exact h

theorem union (h : Stable H S) (g : Stable H T) : Stable H (S ∪ T) := by
  intro f hf
  by_cases p : ∀ᶠ n in (U : Filter ℕ), f n ∈ S
  · exact h _ p
  exact g f (((not_eventually.mp p).eventually.and hf).mono fun _ e => e.2.resolve_left e.1)

theorem unary (h : Stable H S) (op : A → A)
    (c : ∀ f : ℕ → A, seq U f ∈ H → seq U (fun n => op (f n)) ∈ H) :
    Stable H (op '' S) := by
  intro f hf
  obtain ⟨y,hy⟩ := ev_choose (p := fun n a => a ∈ S ∧ op a = f n) hf
  rw [← (seq_eq (f := fun n => op (y n))).mpr (hy.mono fun _ e => e.2)]
  exact c _ (h _ (hy.mono fun _ e => e.1))

theorem binary (h : Stable H S) (op : A → A → A)
    (c : ∀ f g : ℕ → A, seq U f ∈ H → seq U g ∈ H →
      seq U (fun n => op (f n) (g n)) ∈ H) :
    Stable H (Set.image2 op S S) := by
  intro f hf
  have ex : ∀ᶠ n in (U : Filter ℕ), ∃ p : A × A, p.1 ∈ S ∧ p.2 ∈ S ∧ op p.1 p.2 = f n := by
    filter_upwards [hf] with n hn
    obtain ⟨a,ha,b,hb,e⟩ := hn
    exact ⟨(a,b),ha,hb,e⟩
  obtain ⟨y,hy⟩ := ev_choose ex
  rw [← (seq_eq (f := fun n => op (y n).1 (y n).2)).mpr (hy.mono fun _ e => e.2.2)]
  exact c (fun n => (y n).1) (fun n => (y n).2)
    (h _ (hy.mono fun _ e => e.1)) (h _ (hy.mono fun _ e => e.2.1))

end Stable

/-- A bounded format controls a sequence of coefficients even when
the coefficients are allowed to vary arbitrarily within that format. -/
structure Formats (F : Subfield A) (H : Subfield (Ultra U A)) where
  cell : ℕ → Set A
  mono : Monotone cell
  cover : ∀ x ∈ F, ∃ n, x ∈ cell n
  stable : ∀ n, Stable H (cell n)

namespace Formats

def tower (g : ℕ → Set A) : ℕ → Set A
  | 0 => {1}
  | n+1 =>
    let D := tower g n
    D ∪ (g n ∪ ((-·) '' D ∪ ((·⁻¹) '' D ∪
      (Set.image2 (· + ·) D D ∪ Set.image2 (· * ·) D D))))

theorem tower_mono (g : ℕ → Set A) : Monotone (tower g) :=
  monotone_nat_of_le_succ fun n => by rw [tower]; exact Set.subset_union_left

theorem tower_stable {g : ℕ → Set A} (hg : ∀ n, Stable H (g n)) (n : ℕ) :
    Stable H (tower g n) := by
  induction n with
  | zero => exact Stable.of_singleton (by rw [map_one]; exact H.one_mem)
  | succ n ih =>
    rw [tower]
    exact ih.union ((hg n).union ((ih.unary _ (fun _ h => H.neg_mem h)).union
      ((ih.unary _ (fun _ h => H.inv_mem h)).union
        ((ih.binary _ (fun _ _ h k => H.add_mem h k)).union
          (ih.binary _ (fun _ _ h k => H.mul_mem h k))))))

theorem tower_cover (g : ℕ → Set A) (x : A) (h : x ∈ Subfield.closure (⋃ n, g n)) :
    ∃ n, x ∈ tower g n := by
  induction h using Subfield.closure_induction with
  | mem x h =>
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    exact ⟨n+1,Or.inr (Or.inl hn)⟩
  | one => exact ⟨0,rfl⟩
  | neg x _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,Or.inr (Or.inr (Or.inl ⟨x,hn,rfl⟩))⟩
  | inv x _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,Or.inr (Or.inr (Or.inr (Or.inl ⟨x,hn,rfl⟩)))⟩
  | add x y _ _ ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨max n m+1,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨x,tower_mono _ (le_max_left ..) hn,y,tower_mono _ (le_max_right ..) hm,rfl⟩))))⟩
  | mul x y _ _ ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    exact ⟨max n m+1,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨x,tower_mono _ (le_max_left ..) hn,y,tower_mono _ (le_max_right ..) hm,rfl⟩))))⟩

def generated {ι : Type*} [Countable ι] [Nonempty ι] {F : Subfield A}
    (g : ι → Set A) (hg : ∀ i, Stable H (g i))
    (inc : F ≤ Subfield.closure (⋃ i, g i)) : Formats F H := by
  let f := (exists_surjective_nat ι).choose
  have hf : Function.Surjective f := (exists_surjective_nat ι).choose_spec
  exact ⟨tower (g ∘ f),tower_mono _,fun x hx =>
    tower_cover _ x (by rw [show ⋃ i, (g ∘ f) i = ⋃ i, g i from hf.iUnion_comp g]
                        exact inc hx),tower_stable (fun n => hg _)⟩

variable {I : Type*} {F : Subfield A} (C : Formats F H)

def Fails (t : Finset (I →₀ ℕ)) (n : ℕ) (x : I → A) : Prop :=
  ∃ a : t → A, (∀ i, a i ∈ C.cell n) ∧
    (∑ i, a i * mval x i.val = 0) ∧ ∃ j, a j ≠ 0

theorem failures {x : I → A} (h : ¬ AlgebraicIndependent F x) :
    ∃ (t : Finset (I →₀ ℕ)) (n : ℕ), C.Fails t n x := by
  classical
  rw [ai_iff,linearIndependent_iff_finset_linearIndependent] at h
  obtain ⟨t,ht⟩ := not_forall.mp h
  rw [li_subfield] at ht
  push Not at ht
  obtain ⟨a,ha,ga,j,hj⟩ := ht
  choose n hn using fun i => C.cover (a i) (ha i)
  obtain ⟨m,hm⟩ := (Finset.univ.image n).exists_le
  exact ⟨t,m,a,fun i => C.mono (hm _ (Finset.mem_image_of_mem n (Finset.mem_univ i)))
    (hn i),ga,j,hj⟩

theorem persists {x : ℕ → I → A} {t : Finset (I →₀ ℕ)} {k : ℕ}
    (h : ∀ m, C.Fails t k (x m)) :
    ¬ AlgebraicIndependent H (fun i => seq U fun n => x n i) := by
  classical
  choose a ha e w using h
  intro g
  have l := linearIndependent_iff_finset_linearIndependent.mp (ai_iff.mp g) t
  have free := li_subfield.mp l (fun i => seq U fun m => a m i)
    (fun i => C.stable k _ (Eventually.of_forall fun m => ha m i))
  have eq : ∑ i : t, seq U (fun m => a m i) *
      mval (fun j => seq U fun m => x m j) i.val = 0 := by
    simp_rw [←seq_mval]
    rw [← show seq U (fun m => ∑ i : t, a m i * mval (x m) i.val) =
      ∑ i : t, seq U (fun m => a m i) * seq U (fun m => mval (x m) i.val) from
        seq_sum _ (fun i m => a m i * mval (x m) i.val)]
    exact seq_zero.mpr (Eventually.of_forall e)
  have bad : ∀ᶠ m in (U : Filter ℕ), ∀ i, a m i = 0 :=
    eventually_all.mpr fun i => seq_zero.mp (free eq i)
  obtain ⟨m,hm⟩ := bad.exists
  obtain ⟨j,hj⟩ := w m
  exact hj (hm j)
end Formats

end Crossings.Parameters
