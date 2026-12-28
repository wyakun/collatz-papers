module
public import Crossings.Arithmetic.Transport
public import Crossings.Monomials
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Basis inequalities over finite and infinite sets of places. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter External Set Submodule

open scoped Topology
namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)


variable {I : Type*}

private theorem img_eq (x : I → s.L) (u : Finset I) :
    range (fun i : u => x i.val) = x '' (u : Set I) := by
  exact (Set.image_eq_range _ _).symm

theorem basis_cost (input : Schlickewei) (S : Finset Place) (hi : none ∈ S)
    (x : I → s.L) (u : Finset I) (hu : LinearIndepOn s.K x (u : Set I))
    (b : Place → Finset I) (hb : ∀ v ∈ S, LinearIndepOn s.K x (b v : Set I))
    (hs : ∀ v ∈ S, span s.K (x '' (b v : Set I)) = span s.K (x '' (u : Set I))) :
    ∑ v ∈ S, ∑ i ∈ b v, s.w v (x i) ≤ (u.card:ℝ) * ∑ i ∈ u, s.E S (x i) := by
  classical
  let z := fun i : u => x i.val
  have hz : LinearIndependent s.K z := hu
  have y (v : Place) (hv : v ∈ S) : ∃ f : u → s.L, LinearIndependent s.K f ∧
      (∀ i, f i ∈ span s.K (range z)) ∧
      (∑ i ∈ b v, s.w v (x i)) = ∑ i, s.w v (f i) := by
    let g := fun j : b v => x j.val
    have hg : LinearIndependent s.K g := hb _ hv
    have ha : span s.K (range g) = span s.K (range z) := by
      unfold g z
      rw [s.img_eq,s.img_eq,hs v hv]
    have ce : Fintype.card u = Fintype.card (b v) := by
      rw [← finrank_span_eq_card hz,← finrank_span_eq_card hg,ha]
    let e := Fintype.equivOfCardEq ce
    refine ⟨g ∘ e,hg.comp _ e.injective,fun i => ha ▸ subset_span (mem_range_self (e i)),?_⟩
    rw [← Finset.sum_attach (b v) (fun i => s.w v (x i))]
    exact (e.sum_comp (fun i => s.w v (g i))).symm
  choose! f hf sf ef using y
  rw [Finset.sum_congr rfl ef,← Finset.sum_attach u (fun i => s.E S (x i))]
  rw [show u.card = Fintype.card u by simp]
  cases isEmpty_or_nonempty (↥u) with
  | inl h => simp
  | inr h =>
    exact (s.transport input _ hi z hz f hf sf).trans
      (mul_le_mul_of_nonneg_left (s.A_upper S z) (by positivity))

theorem many_summable [Fintype I] (x : I → s.L) (b : Place → Finset I) :
    Summable fun v => ∑ i ∈ b v, s.w v (x i) := by
  have h : Summable (fun v => ∑ i, |s.w v (x i)|) :=
    summable_sum fun i _ => (s.summable (x i)).abs
  apply Summable.of_norm_bounded h
  intro v
  rw [Real.norm_eq_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _))

theorem basis_bound [Fintype I] (input : Schlickewei)
    (x : I → s.L) (hx : ∀ i, x i ∈ s.O)
    (b : Place → Finset I) (hb : ∀ v, LinearIndepOn s.K x (b v : Set I))
    (hs : ∀ v, span s.K (x '' (b v : Set I)) = span s.K (range x)) :
    ∑' v, ∑ i ∈ b v, s.w v (x i) ≤ 0 := by
  have r := (tendsto_finsetSum (b none) fun i _ => s.E_limit (x i)).const_mul
    ((b none).card:ℝ)
  have eq : ∑ i ∈ b none, s.e (x i) = 0 := Finset.sum_eq_zero fun i _ => hx i
  rw [eq,mul_zero] at r
  apply le_of_tendsto_of_tendsto (s.many_summable x b).hasSum r
  filter_upwards [ev_mem (none : Place)] with S hi
  exact s.basis_cost input S hi x _ (hb none) b (fun v _ => hb v)
    (fun v _ => (hs v).trans (hs none).symm)


theorem finite_budget (input : Schlickewei) (S : Finset Place) (hi : none ∈ S)
    {u : Finset s.L} (hu : ∀ x ∈ u, s.E S x = 0) :
    BasisBound s.K (fun v : S => s.w v) u := by
  classical
  intro t sub ht b hb hs
  let B : Place → Finset s.L := fun v => if e : v ∈ S then b ⟨v,e⟩ else t
  have he (v : Place) (hv : v ∈ S) : B v = b ⟨v,hv⟩ := by simp [B,hv]
  have l : ∀ v ∈ S, LinearIndepOn s.K id (B v : Set s.L) := by
    intro v hv
    rw [he v hv]
    exact hb _
  have g : ∀ v ∈ S, span s.K (id '' (B v : Set s.L)) = span s.K (id '' (t : Set s.L)) := by
    intro v hv
    rw [he v hv,Set.image_id,Set.image_id]
    exact hs _
  have e : ∑ i ∈ t, s.E S (id i) = 0 := Finset.sum_eq_zero fun i hi => hu i (sub hi)
  have h := s.basis_cost input S hi id t ht B l g
  rw [e,mul_zero,← Finset.sum_attach S (fun v => ∑ i ∈ B v, s.w v (id i))] at h
  change ∑ v : S, ∑ i ∈ B v.val, s.w v.val i ≤ 0 at h
  simp only [he _ (Subtype.property _)] at h
  exact h

end Scale
end Crossings.Arithmetic
