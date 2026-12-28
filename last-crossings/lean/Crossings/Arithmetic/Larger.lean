module
public import Crossings.Arithmetic.ArithmeticData

/-! Choosing a larger scale to separate unrestricted products. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Set Submodule External

open scoped Topology
namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)


theorem scale_le {t : Scale U} (h : s.Bdd t.H) : t.L ≤ s.L := by
  intro x hx
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := (show t.Bdd (heightSeq (rep x)) from hx)
  show s.Bdd (heightSeq (rep x))
  refine ⟨max D 0 * C,?_⟩
  filter_upwards [hC,hD,t.pos] with n a b p
  rw [mul_assoc]
  exact b.trans ((mul_le_mul_of_nonneg_right (le_max_left _ 0) p.le).trans
    (mul_le_mul_of_nonneg_left a (le_max_right _ _)))

theorem scale_strict {t : Scale U} (h : t.Bdd s.H) (lt : ¬ t.L ≤ s.L) : t.Rate s.H 0 := by
  have a := h.rate (s.pos.mono fun _ h => h.le)
  have b := (t.rate_const 0).le a (s.pos.mono fun _ h => h.le)
  obtain e|p := b.eq_or_lt
  · exact e.symm ▸ a
  have ep := half_pos p
  exfalso
  apply lt
  apply s.scale_le
  refine ⟨(t.rate s.H / 2)⁻¹,?_⟩
  filter_upwards [a.lower (half_lt_self p)] with n hn
  exact (le_inv_mul_iff₀ ep).mpr hn.le

theorem scale_small {t : Scale U} (h : t.Rate s.H 0) : s.L ≤ t.small := by
  intro x hx
  obtain ⟨C,hC⟩ := (show s.Bdd (heightSeq (rep x)) from hx)
  have g := h.mul C
  rw [mul_zero] at g
  show t.Rate (heightSeq (rep x)) 0
  exact (t.rate_const 0).squeeze g (hC.mono fun _ h => ⟨ht_nonneg _,h⟩)

def augment {ι : Type*} (u : Finset ι) (z : ι → Q U) : Scale U where
  H n := s.H n + ∑ i ∈ u, heightSeq (rep (z i)) n
  large := tendsto_atTop_mono (fun _ => le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => ht_nonneg _)) s.large

theorem augment_ge {ι : Type*} (u : Finset ι) (z : ι → Q U) :
    (s.augment u z).Bdd s.H := by
  refine ⟨1,Eventually.of_forall fun n => ?_⟩
  rw [one_mul]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ht_nonneg _)

theorem augment_mem {ι : Type*} {u : Finset ι} {z : ι → Q U} {i} (hi : i ∈ u) :
    z i ∈ (s.augment u z).L := by
  show (s.augment u z).Bdd (heightSeq (rep (z i)))
  refine ⟨1,?_⟩
  filter_upwards [s.pos] with n hn
  rw [one_mul]
  exact (Finset.single_le_sum (f := fun j => heightSeq (rep (z j)) n)
    (fun _ _ => ht_nonneg _) hi).trans (le_add_of_nonneg_left hn.le)

theorem exists_larger {ι : Type*} (u : Finset ι) (z : ι → Q U)
    (h : ∃ i ∈ u, z i ∉ s.L) :
    ∃ t : Scale U, s.L ≤ t.small ∧ (∀ i ∈ u, z i ∈ t.L) ∧ ∃ i ∈ u, z i ∉ t.small := by
  let t := s.augment u z
  have g : ∀ i ∈ u, z i ∈ t.L := fun _ hi => s.augment_mem hi
  obtain ⟨i,hi,hz⟩ := h
  have e : t.Rate s.H 0 := s.scale_strict (s.augment_ge u z) fun w => hz (w (g i hi))
  refine ⟨t,s.scale_small e,g,?_⟩
  by_contra! all
  have a := e.add (rate_sum u (a := fun j => heightSeq (rep (z j))) (b := fun _ => 0)
    (fun j hj => all j hj))
  simp only [Finset.sum_const_zero,zero_add] at a
  exact zero_ne_one (a.unique t.rate_self)

end Scale

section
variable {A B : Type*} [Field A] [Field B] {I : Type*} [Fintype I]

theorem li_subfield {K : Subfield A} {z : I → A} :
    LinearIndependent K z ↔
      ∀ a : I → A, (∀ i, a i ∈ K) → ∑ i, a i * z i = 0 → ∀ i, a i = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a ha g i
    exact congrArg Subtype.val (h (fun j => ⟨a j,ha j⟩) g i)
  · intro h a g i
    exact Subtype.ext (h (fun j => (a j).val) (fun j => (a j).property) g i)

theorem li_map {K : Subfield A} {z : I → A} (f : A →+* B) :
    LinearIndependent (K.map f) (f ∘ z) ↔ LinearIndependent K z := by
  rw [li_subfield,li_subfield]
  constructor
  · intro h a ha e i
    apply f.injective
    rw [map_zero]
    apply h (f ∘ a) (fun j => ⟨_,ha j,rfl⟩)
    simpa [Function.comp] using congrArg f e
  · intro h a ha e i
    choose b hb be using (show ∀ i, ∃ x ∈ K, f x = a i from ha)
    rw [← be,h b hb, map_zero]
    apply f.injective
    rw [map_zero,map_sum]
    simpa only [map_mul,be,Function.comp_apply] using e

theorem li_mono {K L : Subfield A} {z : I → A} (le : K ≤ L)
    (h : LinearIndependent L z) : LinearIndependent K z :=
  li_subfield.mpr fun a ha => li_subfield.mp h a (fun i => le (ha i))

theorem span_scalar_mono {K L : Subfield A} (le : K ≤ L) {T : Set A} {x : A}
    (h : x ∈ span K T) : x ∈ span L T := by
  induction h using Submodule.span_induction with
  | mem _ g => exact subset_span g
  | zero => exact zero_mem _
  | add _ _ _ _ x y => exact add_mem x y
  | smul a _ _ ih => exact smul_mem _ (⟨a.val,le a.property⟩ : L) ih

theorem span_scalar_closed {K L : Subfield A} (le : K ≤ L) {T : Set A}
    (sub : T ⊆ L) {x : A} (h : x ∈ span K T) : x ∈ L := by
  induction h using Submodule.span_induction with
  | mem _ g => exact sub g
  | zero => exact zero_mem _
  | add _ _ _ _ x y => exact add_mem x y
  | smul a _ _ ih => exact L.mul_mem (le a.property) ih

omit [Fintype I] in
theorem li_ratio {K : Subfield A} {z : I → A} (h : LinearIndependent K z)
    (i j : I) (hz : z i / z j ∈ K) : i = j :=
  h.eq_of_smul_apply_eq_smul_apply 1 ⟨_,hz⟩ i j one_ne_zero
    (by rw [one_smul]; exact (div_mul_cancel₀ _ (h.ne_zero j)).symm)
end

namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)

theorem K_map : s.K.map s.L.subtype = s.small := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro h
    exact ⟨⟨x,s.small_le h⟩,h,rfl⟩

theorem small_units {I : Type*} [Fintype I] (input : Schlickewei)
    {z : I → Q U} {P : Finset Pr} (hz : ∀ i, Pure P (z i)) (hl : ∀ i, z i ∈ s.L)
    (dis : ∀ i j, z i / z j ∈ s.small → i = j) : LinearIndependent s.small z := by
  let y := fun i => (⟨z i,hl i⟩ : s.L)
  have h : ∀ i, s.SU (places P) (y i) := fun i => s.pure_su (hz i)
  have n : ∀ i, y i ≠ 0 := fun i e => (hz i).nz (congrArg Subtype.val e)
  have sep : Function.Injective (fun i v => s.w v (y i)) := by
    intro i j e
    apply dis
    exact (s.SU_ratio (h i) (h j) (n i) (n j)).mpr fun v _ => congrFun e v
  have a := (li_map s.L.subtype).mpr (s.units_li input (inf_mem P) h n sep)
  rw [s.K_map] at a
  exact a

theorem small_no_one (input : Schlickewei) {P : Finset Pr}
    (u : Finset (Q U)) (hu : ∀ x ∈ u, Pure P x ∧ x ∈ s.L ∧ x ∉ s.small) :
    (1:Q U) ∉ span s.small (u : Set (Q U)) := by
  classical
  obtain ⟨b,sub,eq,hb⟩ := exists_linearIndependent s.small (u : Set (Q U))
  have g (x) (h : x ∈ b) := hu x (sub h)
  have one : (1:Q U) ∉ b := fun h => (g _ h).2.2 s.small.one_mem
  let t := insert (1:Q U) b
  let _ := (((u.finite_toSet).subset sub).insert (1:Q U)).fintype
  have f : ∀ x : t, Pure P x.val ∧ x.val ∈ s.L := by
    rintro ⟨x,e|e⟩
    · subst x
      exact ⟨pure_one _ _,s.L.one_mem⟩
    · exact ⟨(g x e).1,(g x e).2.1⟩
  have d : ∀ x y : t, x.val / y.val ∈ s.small → x = y := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    apply Subtype.ext
    change x / y ∈ s.small at h
    change x = y
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact hx.trans hy.symm
    · subst x
      rw [one_div] at h
      exact ((g y hy).2.2 (by simpa using s.small.inv_mem h)).elim
    · subst y
      rw [div_one] at h
      exact ((g x hx).2.2 h).elim
    · exact congrArg Subtype.val (li_ratio hb ⟨x,hx⟩ ⟨y,hy⟩ h)
  have h : LinearIndepOn s.small id t :=
    s.small_units input (z := fun x : t => x.val) (fun i => (f i).1) (fun i => (f i).2) d
  rw [←eq]
  exact ((linearIndepOn_id_insert one).mp h).2

/-- The obstruction at the original scale descends to a strictly
smaller support after projection to the small class at the larger scale. -/
theorem no_one (input : Schlickewei) {P : Finset Pr}
    (u : Finset (Q U)) (hu : ∀ x ∈ u, Pure P x ∧ x ∉ s.L) :
    (1:Q U) ∉ span s.L (u : Set (Q U)) := by
  classical
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    intro he
    obtain e|⟨i,hi⟩ := u.eq_empty_or_nonempty
    · simp [e] at he
    obtain ⟨t,st,g,j,hj,pj⟩ := s.exists_larger u id ⟨i,hi,(hu i hi).2⟩
    let v := u.filter fun x => x ∈ t.small
    let w := u.filter fun x => x ∉ t.small
    have sv : v ⊂ u := by
      refine ⟨Finset.filter_subset _ _,fun h => pj ?_⟩
      exact (Finset.mem_filter.mp (h hj)).2
    have eq : (u : Set (Q U)) = (v : Set (Q U)) ∪ (w : Set (Q U)) := by
      ext x
      simp only [v,w,Finset.mem_coe,Finset.mem_filter,Set.mem_union]
      tauto
    rw [eq,span_union,Submodule.mem_sup] at he
    obtain ⟨a,ha,b,hb,ab⟩ := he
    have na := ih v sv (fun x h => hu x (sv.1 h))
    have nb : b ≠ 0 := by
      intro e
      rw [e,add_zero] at ab
      exact na (ab ▸ ha)
    have ak : a ∈ t.small :=
      span_scalar_closed st (fun _ h => (Finset.mem_filter.mp h).2) ha
    have bk : b ∈ t.small := by
      rw [show b = 1 - a by rw [← ab,add_sub_cancel_left]]
      exact t.small.sub_mem t.small.one_mem ak
    apply t.small_no_one input (P := P) w
    · intro x hx
      obtain ⟨h,k⟩ := Finset.mem_filter.mp hx
      exact ⟨(hu x h).1,g x h,k⟩
    · have h := smul_mem _ (⟨b⁻¹,t.small.inv_mem bk⟩ : t.small)
        (span_scalar_mono st hb)
      change b⁻¹ * b ∈ _ at h
      rwa [inv_mul_cancel₀ nb] at h

theorem ratio_of_mem (input : Schlickewei) {P : Finset Pr}
    {x : Q U} (hx : Pure P x) {t : Set (Q U)} (ht : ∀ y ∈ t, Pure P y) (h : x ∈ span s.L t) :
    ∃ y ∈ t, x / y ∈ s.L := by
  by_contra! fail
  have sub {z : Q U} (hz : z ∈ span s.L t) :
      z / x ∈ span s.L ((fun y => y / x) '' t) := by
    induction hz using Submodule.span_induction with
    | mem y hy => exact subset_span (Set.mem_image_of_mem _ hy)
    | zero => rw [zero_div]; exact zero_mem _
    | add _ _ _ _ a b => rw [add_div]; exact add_mem a b
    | smul a y _ ih =>
      change a.val * y / x ∈ _
      rw [mul_div_assoc]
      exact smul_mem _ a ih
  have he := sub h
  rw [div_self hx.nz] at he
  obtain ⟨T,hs,hT⟩ := mem_span_finite_of_mem_span he
  apply s.no_one input (P := P) T _ hT
  intro z hz
  obtain ⟨y,hy,rfl⟩ := hs hz
  exact ⟨(ht y hy).div hx,fun a => fail y hy (by simpa using s.L.inv_mem a)⟩

/-- Lemma 2.3, the linear independence assertion. -/
theorem unrestricted_li (input : Schlickewei) {P : Finset Pr} {I : Type*}
    {z : I → Q U} (hz : ∀ i, Pure P (z i))
    (sep : ∀ i j, z i / z j ∈ s.L → i = j) : LinearIndependent s.L z := by
  rw [linearIndependent_iff_notMem_span]
  intro i h
  obtain ⟨_,⟨j,hj,rfl⟩,hji⟩ := s.ratio_of_mem input (hz i)
    (by rintro _ ⟨j,_,rfl⟩; exact hz j) h
  exact hj.2 (sep i j hji).symm

end Scale
end Crossings.Arithmetic
