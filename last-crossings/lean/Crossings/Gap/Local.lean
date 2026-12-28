module
public import Crossings.Gap.TraceBounds
public import Crossings.Classes

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open Filter IntermediateField
open scoped Topology
variable [CharZero K]

theorem trace_error {F : IntermediateField D.B L} {E : IntermediateField F L}
    [FiniteDimensional F E] {z : E} (hz : IsAlgebraic D.B (z : L)) (ho : (z : L) ∈ D.O) :
    let a := (z : L) - algebraMap F L (meanTrace F E z)
    a ∈ D.O ∧ (a ≠ 0 → ∀ v, D.w v (z : L) ≤ D.w v a) := by
  obtain ⟨hm,hw⟩ := D.meanTrace_control hz ho
  let t := algebraMap F L (meanTrace F E z)
  refine ⟨D.O.sub_mem ho hm,?_⟩
  intro hn v
  have ne : (z : L) ≠ 0 := by
    intro h
    have hz : z = 0 := Subtype.ext h
    exact hn (by simp [hz])
  change D.w v (z : L) ≤ D.w v ((z : L) - t)
  by_cases ht : t = 0
  · rw [ht,sub_zero]
  rw [sub_eq_add_neg] at hn ⊢
  refine le_trans ?_ (D.w_add v _ _ ne (neg_ne_zero.mpr ht) hn)
  rw [D.w_neg]
  exact le_min le_rfl (hw ht v)

omit [CharZero K] in
theorem mem_B_mem_extension {F : IntermediateField D.B L} {u : L} (hu : u ∈ D.B) : u ∈ F :=
  F.algebraMap_mem ⟨u,hu⟩

/-- Projecting a nearby point to the field of the other point. -/
theorem project_error {F : IntermediateField D.B L} {y r : L} {u : Lˣ}
    (hy : IsAlgebraic D.B y) (hr : IsAlgebraic D.B r) (hf : r ∈ F)
    (hu : u ∈ D.G) (ho : (y-r)/(u : L) ∈ D.O) :
    let a := (y-D.project F y)/(u : L)
    a ∈ D.O ∧ (a ≠ 0 → ∀ v, D.w v ((y-r)/(u : L)) ≤ D.w v a) := by
  let E := IntermediateField.adjoin F ({y} : Set L)
  let p := AdjoinSimple.gen F y
  let b : F := ⟨r,hf⟩
  let c : F := ⟨u,D.mem_B_mem_extension (D.unit_mem hu)⟩
  let z : E := c⁻¹ • (p - algebraMap F E b)
  let _ : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional (hy.tower_top F).isIntegral
  have eq : (z : L) = (y-r)/(u : L) := by
    change (u : L)⁻¹ * (y-r) = _
    rw [div_eq_mul_inv,mul_comm]
  have alg : IsAlgebraic D.B (z : L) := by
    rw [eq,div_eq_mul_inv]
    exact (hy.sub hr).mul (isAlgebraic_algebraMap ((⟨u,D.unit_mem hu⟩ : D.B)⁻¹))
  have err := D.trace_error (F := F) (E := E) (z := z) alg (eq.symm ▸ ho)
  have defeq : (z : L) - algebraMap F L (meanTrace F E z) = (y-D.project F y)/(u : L) := by
    have trace : meanTrace F E z = c⁻¹ * (meanTrace F E p - b) := by
      rw [show z = c⁻¹ • (p - algebraMap F E b) from rfl, map_smul,map_sub,meanTrace_algebraMap,
        smul_eq_mul]
    rw [eq,trace]
    change (y-r)/(u : L) - (u : L)⁻¹ * (D.project F y - r) = _
    simp only [div_eq_mul_inv]
    ring
  dsimp only at err
  rw [defeq,eq] at err
  exact err

section Nearby

variable {T : Type} [TopologicalSpace T]
    (r : T → L) (u : T → Lˣ)
    (hr : ∀ t, IsAlgebraic D.B (r t)) (hu : ∀ t, u t ∈ D.G)
    (ho : ∀ t, ∀ᶠ s in 𝓝 t, (r t - r s)/(u t : L) ∈ D.O)
    (hw : ∀ t v, Tendsto (fun s => D.w v ((r t - r s)/(u t : L))) (𝓝 t) (𝓝 0))

include hr hu ho hw in
/-- Local inclusion, obtained by excluding finitely many possible errors
using one place for each. No sequential or first-countability assumption
on the parameter space is required. -/
theorem local_inclusion (t : T) :
    ∀ᶠ s in 𝓝 t, IntermediateField.adjoin D.B ({r t} : Set L) ≤
      IntermediateField.adjoin D.B ({r s} : Set L) := by
  classical
  let S := (fun x => (r t - x)/(u t : L)) '' range (fun F => D.project F (r t))
  have hf : S.Finite := (D.project_finite (hr t)).image _
  let F := fun s => IntermediateField.adjoin D.B ({r s} : Set L)
  let a := fun s => (r t - D.project (F s) (r t))/(u t : L)
  have ha (s : T) : a s ∈ S := ⟨_,⟨F s,rfl⟩,rfl⟩
  have all : ∀ᶠ s in 𝓝 t, ∀ x ∈ S, a s = x → x ∈ D.B := by
    rw [eventually_all_finite hf]
    intro x _
    by_cases hb : x ∈ D.B
    · exact Eventually.of_forall fun _ _ => hb
    have hn : x ≠ 0 := fun h => hb (h.symm ▸ D.B.zero_mem)
    by_cases hx : x ∈ D.O
    · have ex : ∃ v, D.w v x < 0 := by
        by_contra! h
        obtain ⟨c,rfl⟩ := D.small _ hx h
        exact hb (D.B.algebraMap_mem c)
      obtain ⟨v,hv⟩ := ex
      filter_upwards [ho t,(hw t v).eventually (eventually_gt_nhds hv)] with s h₁ h₂
      intro he
      have b := D.project_error (hr t) (hr s) (mem_adjoin_simple_self D.B (r s)) (hu t) h₁
      have bound := b.2 (show a s ≠ 0 from he.symm ▸ hn) v
      exact (h₂.not_ge (he ▸ bound)).elim
    filter_upwards [ho t] with s h₁
    intro he
    have b := D.project_error (hr t) (hr s) (mem_adjoin_simple_self D.B (r s)) (hu t) h₁
    exact (hx (he ▸ b.1)).elim
  filter_upwards [all] with s hs
  rw [adjoin_simple_le_iff]
  have m := D.mem_B_mem_extension (F := F s) (hs _ (ha s) rfl)
  have n := (F s).mul_mem m (D.mem_B_mem_extension (D.unit_mem (hu t)))
  unfold a at n
  rw [div_mul_cancel₀ _ (u t).ne_zero] at n
  simpa using (F s).add_mem n (D.project_mem (F s) (r t))

include hr hu ho hw in
/-- Relative closedness of an arbitrary B-class inside the parameter
space T of one algebraic class. -/
theorem closed_fiber (t₀ : T) : IsClosed {t | r t - r t₀ ∈ D.B} := by
  let f := fun t => r t - r t₀
  have hf (t s : T) : f t - f s = r t - r s := sub_sub_sub_cancel_right ..
  have inc := D.local_inclusion f u (fun t => (hr t).sub (hr t₀)) hu
    (by simpa only [hf]) (by simpa only [hf])
  let E := fun t => IntermediateField.adjoin D.B ({f t} : Set L)
  have eq : {t | r t - r t₀ ∈ D.B} = {t | E t = ⊥} := by
    ext t
    change f t ∈ D.B ↔ E t = ⊥
    rw [← le_bot_iff,adjoin_simple_le_iff,IntermediateField.mem_bot]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨x,hx⟩; exact hx ▸ x.property⟩
  rw [eq]
  exact Crossings.closed_least_fiber E inc

open TopologicalSpace in
include hr hu ho hw in
theorem field_strata [SecondCountableTopology T]
    {U : Type*} (q : T → U)
    (hq : ∀ t, ∀ᶠ s in 𝓝 t, IntermediateField.adjoin D.B ({r t} : Set L) =
      IntermediateField.adjoin D.B ({r s} : Set L) → q s = q t) :
    (range q).Countable := by
  let A := {E : IntermediateField D.B L // FiniteDimensional D.B E}
  let E : T → A := fun t => ⟨IntermediateField.adjoin D.B ({r t} : Set L),
    IntermediateField.adjoin.finiteDimensional (hr t).isIntegral⟩
  refine Crossings.countable_strata E (fun F => Module.finrank D.B F.val) q ?_
    (D.local_inclusion r u hr hu ho hw) ?_
  · intro a b h₁ h₂
    let _ : FiniteDimensional D.B b.val := b.property
    exact Subtype.ext (IntermediateField.eq_of_le_of_finrank_eq h₁ h₂)
  exact fun t => (hq t).mono fun s hs e => hs (congrArg Subtype.val e)

end Nearby

end Data
end Crossings.Gap

