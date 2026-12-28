module
public import Crossings.Arithmetic.Budget

/-! Units outside a finite set at a given scale and Lemma 2.2. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter External Set Submodule

open scoped Topology
namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)


variable {S T : Finset Place} {x y : s.L}

theorem E_le (S : Finset Place) (x : s.L) : s.E S x ≤ s.h x :=
  (s.E_spec S x).le (s.h_spec x) (Eventually.of_forall fun _ => tail_le _ _)

theorem E_anti (h : S ⊆ T) (x : s.L) : s.E T x ≤ s.E S x :=
  sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_max_right _ _)) _

theorem e_le_E (S : Finset Place) (x : s.L) : s.e x ≤ s.E S x :=
  le_of_tendsto (s.E_limit x) ((eventually_ge_atTop S).mono fun _ h => s.E_anti h x)

theorem E_small (S : Finset Place) (h : x ∈ s.K) : s.E S x = 0 :=
  le_antisymm ((s.E_le S x).trans_eq ((s.mem_K _).mp h)) (s.E_nonneg _ _)

theorem E_inv (S : Finset Place) (x : s.L) :
    s.E S x⁻¹ = s.E S x - ∑ v ∈ S, s.w v x := by
  have a : (∑ v ∈ S, s.w v x) =
      (∑ v ∈ S, max (s.w v x) 0) - ∑ v ∈ S, max (-s.w v x) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (decomp _).symm
  simp only [E,h_inv,w_inv,neg_neg,a]
  ring

/-- Both the numerator and denominator costs tend to zero outside S.
The zero element is allowed for closure lemmas. -/
def SU (S : Finset Place) (x : s.L) := s.E S x = 0 ∧ s.E S x⁻¹ = 0

variable {s}

theorem SU.mono (h : s.SU S x) (a : S ⊆ T) : s.SU T x :=
  ⟨le_antisymm ((s.E_anti a x).trans_eq h.1) (s.E_nonneg _ _),
    le_antisymm ((s.E_anti a x⁻¹).trans_eq h.2) (s.E_nonneg _ _)⟩

theorem SU.mem (h : s.SU S x) : x ∈ s.O :=
  (s.mem_O x).mpr (le_antisymm ((s.e_le_E S x).trans_eq h.1) (s.e_nonneg x))

theorem SU.balance (h : s.SU S x) : ∑ v ∈ S, s.w v x = 0 := by
  have g := s.E_inv S x
  rw [h.1,h.2] at g
  linarith

theorem SU.outside (h : s.SU S x) (v : Place) (hv : v ∉ S) : s.w v x = 0 := by
  have e := (h.mono (Finset.subset_insert v S)).balance
  rwa [Finset.sum_insert hv,h.balance,add_zero] at e

theorem SU.criterion (h : s.SU S x) (a : ∀ v ∈ S, s.w v x = 0) : x ∈ s.K := by
  apply s.zero_rates h.mem
  intro v
  by_cases hv : v ∈ S
  · exact (a v hv).ge
  exact (h.outside v hv).ge

theorem SU.inv (h : s.SU S x) : s.SU S x⁻¹ := ⟨h.2,by rw [inv_inv]; exact h.1⟩

theorem SU.mul (h : s.SU S x) (k : s.SU S y) : s.SU S (x*y) := by
  have t {a b : s.L} (ha : s.E S a = 0) (hb : s.E S b = 0) : s.E S (a*b) = 0 :=
    le_antisymm ((s.E_mul S a b).trans_eq (by rw [ha,hb,add_zero])) (s.E_nonneg _ _)
  exact ⟨t h.1 k.1,by rw [mul_inv]; exact t h.2 k.2⟩

theorem SU.div (h : s.SU S x) (k : s.SU S y) : s.SU S (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

variable (s)

theorem SU_small (S : Finset Place) (h : x ∈ s.K) : s.SU S x :=
  ⟨s.E_small S h,s.E_small S (s.K.inv_mem h)⟩

theorem SU_ratio (hx : s.SU S x) (hy : s.SU S y) (px : x ≠ 0) (py : y ≠ 0) :
    x/y ∈ s.K ↔ ∀ v ∈ S, s.w v x = s.w v y := by
  constructor
  · intro h v _
    exact sub_eq_zero.mp ((s.w_div v px py).symm.trans (s.w_small v h))
  · intro a
    exact (hx.div hy).criterion fun v hv => by rw [s.w_div v px py,a v hv,sub_self]

theorem w_span (v : Place) (r : ℝ) (u : Set s.L) (h : ∀ z ∈ u, r ≤ s.w v z)
    (z : s.L) (hz : z ∈ span s.K u) (hn : z ≠ 0) : r ≤ s.w v z := by
  induction hz using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => contradiction
  | add x y _ _ a b =>
    by_cases hx : x = 0
    · subst x
      rw [zero_add] at hn ⊢
      exact b hn
    by_cases hy : y = 0
    · subst y
      rw [add_zero] at hn ⊢
      exact a hn
    exact (le_min (a hx) (b hy)).trans (s.w_add v hx hy hn)
  | smul c x _ ih =>
    change c.val * x ≠ 0 at hn
    have ⟨p,q⟩ := mul_ne_zero_iff.mp hn
    change r ≤ s.w v (c.val * x)
    rw [s.w_mul v p q,s.w_small v c.property,zero_add]
    exact ih q

variable {I : Type*} [Fintype I] {z : I → s.L}

omit [Fintype I] in
theorem unit_sep (hz : ∀ i, s.SU S (z i))
    (sep : Function.Injective (fun i v => s.w v (z i))) {i j : I}
    (h : ∀ v ∈ S, s.w v (z i) = s.w v (z j)) : i = j := by
  apply sep
  funext v
  by_cases a : v ∈ S
  · exact h v a
  exact ((hz i).outside v a).trans ((hz j).outside v a).symm

theorem units_li (input : Schlickewei) (hi : none ∈ S)
    (hz : ∀ i, s.SU S (z i)) (hn : ∀ i, z i ≠ 0)
    (sep : Function.Injective (fun i v => s.w v (z i))) :
    LinearIndependent s.K z := by
  classical
  have inj : Function.Injective z := fun i j e => sep (by simp only [e])
  let u := Finset.univ.image z
  have su : ∀ x ∈ u, s.SU S x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hz i
  apply (linearIndepOn_id_range_iff inj).mp
  rw [show range z = (u : Set s.L) by simp [u]]
  apply monomial_independence (s.finite_budget input S hi (fun x h => (su x h).1))
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hn i
  · intro x hx
    exact (Finset.sum_attach S (fun v => s.w v x)).trans (su x hx).balance
  · intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg z (s.unit_sep hz sep fun v hv => h ⟨v,hv⟩)

theorem units_min (input : Schlickewei) (hi : none ∈ S)
    (hz : ∀ i, s.SU S (z i)) (hn : ∀ i, z i ≠ 0)
    (sep : Function.Injective (fun i v => s.w v (z i)))
    (a : I → s.K) (ha : ∀ i, a i ≠ 0) (v : Place) (i : I)
    (lo : ∀ j, s.w v (z i) ≤ s.w v (z j)) :
    (∑ j, a j • z j) ≠ 0 ∧ s.w v (∑ j, a j • z j) = s.w v (z i) := by
  classical
  have inj : Function.Injective z := fun i j e => sep (by simp only [e])
  let u := Finset.univ.image z
  let T := insert v S
  let b := Function.extend z a 0
  have sub : S ⊆ T := Finset.subset_insert _ _
  have hT (i) := (hz i).mono sub
  have su : ∀ x ∈ u, s.SU T x := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact hT j
  have eq (j) : b (z j) = a j := inj.extend_apply a 0 j
  have g : (∑ j, a j • z j) = ∑ y ∈ u, b y • y := by
    rw [show u = Finset.univ.image z from rfl,Finset.sum_image inj.injOn]
    simp only [eq]
  rw [g]
  let w : T := ⟨v,Finset.mem_insert_self _ _⟩
  refine monomial_minimum (s.finite_budget input T (sub hi) (fun x h => (su x h).1))
    ?_ ?_ ?_ w b ?_ (fun r => s.w_span v r (u:Set s.L)) (Finset.mem_image_of_mem z
    (Finset.mem_univ i)) ?_
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact hn j
  · intro x hx
    exact (Finset.sum_attach T (fun p => s.w p x)).trans (su x hx).balance
  · intro x hx y hy h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg z (s.unit_sep hT sep fun p hp => h ⟨p,hp⟩)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    rw [eq]
    exact ha j
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact lo j

end Scale
end Crossings.Arithmetic
