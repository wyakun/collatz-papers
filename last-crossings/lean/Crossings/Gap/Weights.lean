module
public import Crossings.Gap.Pivots
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open MvPolynomial Filter
open scoped Topology
variable {ι : Type} [Fintype ι] {I : Type} [Fintype I]

theorem mon_ne_zero {x : ι → L} (hx : ∀ i, x i ≠ 0) (m : ι →₀ ℕ) :
    mon x m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)

theorem mon_mem {x : ι → L} (hx : ∀ i, x i ∈ D.O) (m : ι →₀ ℕ) :
    mon x m ∈ D.O := D.O.prod_mem fun i _ => D.O.pow_mem (hx i) _

theorem w_mon_add (v : V) {x : ι → L} (hx : ∀ i, x i ≠ 0) (a b : ι →₀ ℕ) :
    D.w v (mon x (a+b)) = D.w v (mon x a) + D.w v (mon x b) := by
  rw [mon_add,D.w_mul _ _ _ (mon_ne_zero hx a) (mon_ne_zero hx b)]

theorem w_mon (v : V) {x : ι → L} (hx : ∀ i, x i ≠ 0) (a : ι →₀ ℕ) :
    D.w v (mon x a) = ∑ i, (a i : ℝ) * D.w v (x i) := by
  rw [mon,D.w_prod v _ _ (fun i _ => pow_ne_zero _ (hx i))]
  simp only [D.w_pow]

theorem total_mon {x : I → Lˣ} (hx : ∀ i, x i ∈ D.G) {z : L} (hz : z ≠ 0)
    (a : Option I →₀ ℕ) :
    ∑' v, D.w v (mon (fun i => i.elim z (fun j => (x j : L))) a) =
    (a none : ℝ) * ∑' v, D.w v z := by
  let u := ∏ i, (x i)^a (some i)
  have hu : u ∈ D.G := D.G.prod_mem fun i _ => D.G.pow_mem (hx i) _
  have h(v : V) :
      D.w v (mon (fun i => i.elim z (fun j => (x j : L))) a) =
      a none * D.w v z + D.w v (u : L) := by
    have eq : mon (fun i => i.elim z (fun j => (x j : L))) a = z^a none * (u : L) := by
      simp [mon,u,Fintype.prod_option]
    rw [eq,D.w_mul _ _ _ (pow_ne_zero _ hz) u.ne_zero,D.w_pow]
  simp only [h]
  rw [((D.summable z).mul_left _).tsum_add (D.summable _),
    D.total_unit hu,add_zero,tsum_mul_left]

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem box_sum (w : (ι →₀ ℕ) → ℝ) (hw : ∀ a b, w (a+b) = w a + w b)
    (d : ι →₀ ℕ) : ∑ a ∈ Finset.Iic d, w a = (Finset.Iic d).card / 2 * w d := by
  have ref : ∑ a ∈ Finset.Iic d, w (d - a) = ∑ a ∈ Finset.Iic d, w a := by
    refine Finset.sum_bij' (fun a _ => d - a) (fun a _ => d - a)
      (fun _ _ => Finset.mem_Iic.mpr tsub_le_self) (fun _ _ => Finset.mem_Iic.mpr tsub_le_self)
      ?_ ?_ (fun a _ => rfl)
    all_goals exact fun _ h => tsub_tsub_cancel_of_le (Finset.mem_Iic.mp h)
  have eq : ∑ a ∈ Finset.Iic d, (w (d - a) + w a) = ∑ _ ∈ Finset.Iic d, w d :=
    Finset.sum_congr rfl fun _ ha => by rw [← hw, tsub_add_cancel_of_le (Finset.mem_Iic.mp ha)]
  rw [Finset.sum_add_distrib,ref,Finset.sum_const,nsmul_eq_mul] at eq
  linarith

theorem box_card (d : ι →₀ ℕ) :
    ((Finset.Iic d).card : ℝ) = ∏ i, ((d i : ℝ) + 1) := by
  rw [Finsupp.card_Iic]
  have eq := Finsupp.prod_fintype d (fun _ n => n + 1) (fun _ => rfl)
  simp only [Finsupp.prod] at eq
  simp only [Nat.card_Iic,eq,Nat.cast_prod, Nat.cast_add,Nat.cast_one]

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_minimum {P : MvPolynomial ι K} {ω : V → ℝ}
    (y : (ι →₀ ℕ) → L) (h : ∀ v, ∃ p ∈ P.support, D.w v (y p) = ω v) :
    Summable ω := by
  have hs : Summable (fun v => ∑ a ∈ P.support, |D.w v (y a)|) :=
    summable_sum fun a _ => (D.summable _).abs
  refine Summable.of_norm_bounded hs fun v => ?_
  obtain ⟨a,ha,he⟩ := h v
  rw [Real.norm_eq_abs,← he]
  exact Finset.single_le_sum (f := fun a => |D.w v (y a)|) (fun a _ => abs_nonneg _) ha

/-- The exact box inequality before taking limits. Summability of the
place-dependent pivots uses only the finiteness of the support. -/
private theorem box_bound {P : MvPolynomial ι K} {x : ι → L}
    (hx : ∀ i, x i ≠ 0) (ho : ∀ i, x i ∈ D.O)
    (hP : P ≠ 0) (ker : ∀ Q, aeval x Q = 0 ↔ P ∣ Q)
    {ω : V → ℝ} (sw : Summable ω)
    (hw : ∀ v, ∃ p ∈ P.support, D.w v (mon x p) = ω v ∧
      ∀ a ∈ P.support, ω v ≤ D.w v (mon x a)) (u : ι →₀ ℕ) :
    ((Finset.Iic (degreeBox P + u)).card : ℝ) / 2 * ∑' v, D.w v (mon x (degreeBox P + u)) ≤
    (Finset.Iic u).card * ∑' v, ω v + (Finset.Iic u).card / 2 * ∑' v, D.w v (mon x u) := by
  let s := Finset.Iic (degreeBox P + u)
  let t := Finset.Iic u
  let W := fun v a => D.w v (mon x a)
  choose p hp mp li sp using fun v => pivot_basis hP ker
    (fun _ ha _ hb => translated_mem ha hb) (reduced_mem u hP) (W v) (D.w_mon_add v hx)
  let b := fun v => s \ t.image (p v + ·)
  have bound := D.finite_basis_bound (mon x) s (fun a _ => D.mon_mem ho a) b
    (fun _ => Finset.sdiff_subset) li sp
  have eq (v : V) : ∑ a ∈ b v, W v a =
      (s.card : ℝ) / 2 * W v (degreeBox P + u) -
      (t.card * ω v + (t.card : ℝ) / 2 * W v u) := by
    obtain ⟨j,hj,hω,mj⟩ := hw v
    have eq : W v (p v) = ω v := le_antisymm ((mp v j hj).trans_eq hω) (mj _ (hp v))
    have sub : t.image (p v + ·) ⊆ s := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      exact translated_mem (hp v) hj
    rw [Finset.sum_sdiff_eq_sub sub,Finset.sum_image (fun _ _ _ _ h => add_left_cancel h)]
    have e (j) : W v (p v+j) = ω v + W v j := by rw [← eq]; exact D.w_mon_add v hx _ _
    simp only [e, Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    unfold s t
    rw [box_sum _ (D.w_mon_add v hx),box_sum _ (D.w_mon_add v hx)]
  change ∑' v, ∑ a ∈ b v, W v a ≤ 0 at bound
  simp only [eq] at bound
  have s₁ := (D.summable (mon x (degreeBox P + u))).mul_left ((s.card : ℝ) / 2)
  have s₂ := sw.mul_left (t.card : ℝ)
  have s₃ := (D.summable (mon x u)).mul_left ((t.card : ℝ) / 2)
  rw [s₁.tsum_sub (s₂.add s₃),s₂.tsum_add s₃, tsum_mul_left,tsum_mul_left,tsum_mul_left,
    sub_nonpos] at bound
  exact bound

private theorem next_limit (C : ℝ) :
    Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [comp_def,Nat.cast_add,Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)

private theorem product_limit (d : Option I →₀ ℕ) :
    Tendsto (fun n : ℕ => ∏ i, (1 + (d (some i) : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
  have h (i : I) :
      Tendsto (fun n : ℕ => 1 + (d (some i) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (next_limit (d (some i))).const_add 1
  simpa using tendsto_finsetProd (f := fun i (n : ℕ) =>
    1 + (d (some i) : ℝ) / ((n : ℝ) + 1)) (a := fun _ => 1) Finset.univ (fun i _ => h i)

private theorem ratio_box (u d : ι →₀ ℕ) :
    ((Finset.Iic (d+u)).card : ℝ) / (Finset.Iic u).card =
      ∏ i, (1 + (d i : ℝ) / ((u i : ℝ) + 1)) := by
  rw [box_card,box_card,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finsupp.add_apply,Nat.cast_add]
  field_simp
  ring

private theorem box_limit [DecidableEq I] (d : Option I →₀ ℕ) (σ W : ℝ)
    (h : ∀ u : Option I →₀ ℕ,
      ((Finset.Iic (d+u)).card : ℝ) / 2 * ((↑((d+u) none) : ℝ) * σ) ≤
        (Finset.Iic u).card * W + (Finset.Iic u).card / 2 * ((u none : ℝ) * σ)) :
    (d none : ℝ) * σ ≤ W := by
  let b := (d none : ℝ)
  have step (l n : ℕ) :
      (∏ i, (1 + (d (some i) : ℝ) / ((n : ℝ) + 1))) *
        ((1 + b / ((l : ℝ)+1)) / 2 * ((b + l) * σ)) ≤ W + (l : ℝ) * σ / 2 := by
    let u : Option I →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => i.elim l (fun _ => n))
    have hu : (0:ℝ) < (Finset.Iic u).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨u,Finset.mem_Iic.mpr le_rfl⟩
    have ratio := ratio_box u d
    rw [Fintype.prod_option] at ratio
    have he : u none = l := rfl
    have hs (i : I) : u (some i) = n := rfl
    simp only [hs,he] at ratio
    calc
      _ = (((Finset.Iic (d+u)).card : ℝ) / (Finset.Iic u).card) / 2 * ((b + l) * σ) := by
        rw [ratio]
        unfold b
        ring
      _ ≤ _ := by
        have bound := h u
        rw [Finsupp.add_apply,Nat.cast_add,he] at bound
        field_simp
        unfold b
        linarith
  have lower (l : ℕ) : b * σ + (b * (b-1) * σ / 2) / ((l : ℝ)+1) ≤ W := by
    have hr := le_of_tendsto' ((product_limit d).mul_const
      ((1 + b / ((l : ℝ)+1)) / 2 * ((b + l) * σ))) (step l)
    rw [one_mul] at hr
    have hpos : (0:ℝ) < (l : ℝ)+1 := by positivity
    field_simp at hr ⊢
    linarith
  simpa using le_of_tendsto' ((next_limit (b * (b-1) * σ / 2)).const_add (b * σ)) lower

/-- Every top-degree monomial minimizes the weight at every place,
by the two consecutive limits over the independent variables and Y. -/
theorem top_minimum {P : MvPolynomial (Option I) K} {g : I → Lˣ} {z : L}
    (hg : ∀ i, g i ∈ D.G) (hz : z ≠ 0) (ho : z ∈ D.O)
    (ker : ∀ Q, aeval (fun i => i.elim z (fun j => (g j : L))) Q = 0 ↔ P ∣ Q)
    {p : Option I →₀ ℕ} (hp : p ∈ P.support) (ht : p none = P.degreeOf none)
    (v : V) {a : Option I →₀ ℕ} (ha : a ∈ P.support) :
    D.w v (mon (fun i => i.elim z (fun j => (g j : L))) p) ≤
    D.w v (mon (fun i => i.elim z (fun j => (g j : L))) a) := by
  classical
  let x : Option I → L := fun i => i.elim z (fun j => (g j : L))
  have hx : ∀ i, x i ≠ 0 := by rintro (_|i); exact hz; exact (g i).ne_zero
  have hxO : ∀ i, x i ∈ D.O := by rintro (_|i); exact ho; exact D.units _ (hg i)
  have hne : P.support.Nonempty := ⟨p,hp⟩
  choose t hm hmin using fun v => Finset.exists_min_image P.support (fun a => D.w v (mon x a)) hne
  let ω := fun v => D.w v (mon x (t v))
  have sw : Summable ω := D.sum_minimum (P := P) (mon x) fun v => ⟨_,hm v,rfl⟩
  have lower : ∑' v, D.w v (mon x p) ≤ ∑' v, ω v := by
    rw [D.total_mon hg hz,ht]
    apply box_limit (degreeBox P)
    intro u
    have hb := D.box_bound hx hxO (support_nonempty.mp hne) ker sw
      (fun v => ⟨_,hm v,rfl,hmin v⟩) u
    unfold x at hb
    rw [D.total_mon hg hz,D.total_mon hg hz] at hb
    exact hb
  refine le_trans ?_ (hmin v a ha)
  by_contra! h
  exact lower.not_gt <| sw.tsum_lt_tsum (i := v) (fun w => hmin w p hp) h (D.summable _)

end Data
end Crossings.Gap

