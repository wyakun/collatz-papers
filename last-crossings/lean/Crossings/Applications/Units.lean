module
public import Crossings.Arithmetic.Transfer
public import Crossings.Gap.Consequences

/-! Outside logarithms, classes modulo small factors, and unrestricted products. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External Set

open scoped Topology
variable {U : Ultrafilter ℕ}


theorem log_split (r : ℝ) : |r| = max r 0 + max (-r) 0 := by
  rcases le_total r 0 with h|h
  · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]
  · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]

/-- Absolute outside log cost. The limiting finite sums stabilize,
so this also computes the sum over all outside places. -/
def absoluteOutside (S : Finset Place) (x : ℚ) := tail S x + tail S x⁻¹

theorem absoluteOutside_eq (S : Finset Place) (x : ℚ) :
    ∀ᶠ T : Finset Place in atTop, ∑ v ∈ T \ S, |lv v x| = absoluteOutside S x := by
  filter_upwards [tail_eq S x,tail_eq S x⁻¹] with T ha hb
  rw [absoluteOutside,← ha,← hb,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [lp,lp,lv_inv,log_split]

namespace Scale
variable (s : Scale U)

theorem SU_iff {S : Finset Place} {x : s.L} {f : ℕ → ℚ} (e : seq U f = x.val) :
    s.SU S x ↔ s.Rate (fun n => absoluteOutside S (f n)) 0 := by
  have h := (s.E_spec' S e).add (s.E_spec' S (x := x⁻¹) (f := fun n => (f n)⁻¹)
    (congrArg Inv.inv e))
  constructor
  · rintro ⟨a,b⟩
    rwa [a,b,add_zero] at h
  · intro l
    have e := h.unique l
    exact ⟨by linarith [s.E_nonneg S x,s.E_nonneg S x⁻¹],
      by linarith [s.E_nonneg S x,s.E_nonneg S x⁻¹]⟩

theorem sum_weights (x : s.L) :
    ∑' v, |s.w v x| ≤ 2 * s.h x := by
  simp only [log_split]
  rw [Summable.tsum_add (s.summable_pos x) (s.summable_neg x)]
  have a := s.e_nonneg x
  have b := s.e_nonneg x⁻¹
  rw [Scale.e] at a b
  simp only [s.w_inv,neg_neg,s.h_inv] at b
  linarith

variable {I : Type*} {z : I → s.L} {S : Finset Place}

theorem unit_inj (hz : ∀ i, s.SU S (z i)) (hn : ∀ i, z i ≠ 0)
    (sep : ∀ i j, z i / z j ∈ s.K → i = j) :
    Function.Injective (fun i v => s.w v (z i)) :=
  fun i j e => sep i j ((s.SU_ratio (hz i) (hz j) (hn i) (hn j)).mpr fun v _ => congrFun e v)

/-- Lemma 2.2 for families of arbitrary cardinality. -/
theorem monomials (st : Schlickewei) (hi : none ∈ S)
    (hz : ∀ i, s.SU S (z i)) (hn : ∀ i, z i ≠ 0)
    (sep : ∀ i j, z i / z j ∈ s.K → i = j) : LinearIndependent s.K z := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro t
  exact s.units_li st hi (z := z ∘ Subtype.val) (fun i => hz i.val)
    (fun i => hn i.val) ((s.unit_inj hz hn sep).comp Subtype.val_injective)

/-- The minimum is attained by some summand and is the actual weight
of the nonzero sum. This holds at any standard place. -/
theorem monomial_value [Fintype I] [Nonempty I] (st : Schlickewei) (hi : none ∈ S)
    (hz : ∀ i, s.SU S (z i)) (hn : ∀ i, z i ≠ 0)
    (sep : ∀ i j, z i / z j ∈ s.K → i = j)
    (a : I → s.K) (ha : ∀ i, a i ≠ 0) (v : Place) :
    (∑ j, a j • z j) ≠ 0 ∧ ∃ i, s.w v (∑ j, a j • z j) = s.w v (z i) ∧
      ∀ j, s.w v (z i) ≤ s.w v (z j) := by
  obtain ⟨i,_,m⟩ := Finset.univ.exists_min_image (fun i => s.w v (z i)) Finset.univ_nonempty
  have h j := m j (Finset.mem_univ j)
  have b := s.units_min st hi hz hn (s.unit_inj hz hn sep) a ha v i h
  exact ⟨b.1,i,b.2,h⟩

/-- Lemma 2.3 with the prime set allowed to vary across the family. -/
theorem arbitrary_products (st : Schlickewei) {y : I → Q U}
    (hy : ∀ i, ∃ P, Pure P (y i)) (sep : ∀ i j, y i / y j ∈ s.L → i = j) :
    LinearIndependent s.L y := by
  classical
  choose P hp using hy
  rw [linearIndependent_iff_finset_linearIndependent]
  intro t
  exact s.unrestricted_li st (P := t.biUnion P)
    (fun i => (hp i.val).mono (Finset.subset_biUnion_of_mem P i.property))
    (fun i j h => Subtype.ext (sep i.val j.val h))

end Scale
end Crossings.Arithmetic

