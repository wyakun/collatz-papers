module
public import Crossings.Gap.Factors
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Fintype.Order

@[expose] public section
noncomputable section
namespace Crossings.Gap
namespace Data
open Set Function
variable {K L V : Type} [Field K] [Field L] [Algebra K L] (D : Data K L V)

open MvPolynomial
variable {ι : Type} [Fintype ι] {A : Type}
  [LinearOrder A]

/-- Evaluation of a coefficient-free monomial. -/
def mon (x : ι → L) (a : ι →₀ ℕ) := ∏ i, x i ^ a i

theorem mon_add (x : ι → L) (a b : ι →₀ ℕ) : mon x (a+b) = mon x a * mon x b := by
  simp [mon, pow_add, Finset.prod_mul_distrib]

theorem eval_sum (x : ι → L) (P : MvPolynomial ι K) :
    aeval x P = ∑ a ∈ P.support, P.coeff a • mon x a := by
  conv_lhs => rw [P.as_sum]
  simp only [map_sum,aeval_monomial,mon, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Algebra.smul_def]

omit [Fintype ι] in
private theorem initial_product {P Q : MvPolynomial ι K} {p q : ι →₀ ℕ}
    {f : (ι →₀ ℕ) → A} (inj : Injective f)
    (ord : ∀ a b c, f a < f b → f (a + c) < f (b + c))
    (hp : p ∈ P.support) (hq : q ∈ Q.support)
    (mp : ∀ a ∈ P.support, f p ≤ f a) (mq : ∀ b ∈ Q.support, f q ≤ f b) :
    p+q ∈ (P*Q).support := by
  classical
  rw [mem_support_iff,coeff_mul,Finset.sum_eq_single_of_mem (p,q)
    (Finset.mem_antidiagonal.mpr rfl)]
  · exact mul_ne_zero (mem_support_iff.mp hp) (mem_support_iff.mp hq)
  rintro ⟨a,b⟩ h₁ h₂
  have eq : a+b = p+q := Finset.mem_antidiagonal.mp h₁
  by_contra ne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ne
  have hlt : f p < f a := by
    refine lt_of_le_of_ne (mp a (mem_support_iff.mpr ha)) ?_
    intro h
    obtain rfl := inj h
    exact h₂ (Prod.ext rfl (add_left_cancel eq))
  have hle : f (p+q) ≤ f (p+b) := by
    rcases (mq b (mem_support_iff.mpr hb)).eq_or_lt with h|h
    · rw [inj h]
    rw [add_comm,add_comm p b]
    exact (ord _ _ _ h).le
  exact (hle.trans_lt (ord p a b hlt)).ne (congrArg f eq.symm)

variable [DecidableEq ι] {P : MvPolynomial ι K} {x : ι → L}
  {s t : Finset (ι →₀ ℕ)} {p : ι →₀ ℕ} {f : (ι →₀ ℕ) → A}

private theorem independent_nonpivots
    (ker : ∀ Q, aeval x Q = 0 ↔ P ∣ Q)
    (reduce : ∀ Q ≠ 0, (P * Q).support ⊆ s → Q.support ⊆ t)
    (inj : Injective f) (ord : ∀ a b c, f a < f b → f (a + c) < f (b + c))
    (hp : p ∈ P.support) (mp : ∀ a ∈ P.support, f p ≤ f a) :
    LinearIndepOn K (mon x) (↑(s \ t.image (p + ·))) := by
  classical
  let u := s \ t.image (p + ·)
  rw [linearIndepOn_finset_iff]
  intro c hc
  let R := ∑ a ∈ u, monomial a (c a)
  have val : aeval x R = 0 := by
    simpa only [R,map_sum,aeval_monomial,mon, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Algebra.smul_def] using hc
  have coeff (a : ι →₀ ℕ) : R.coeff a = if a ∈ u then c a else 0 := by
    simp [R,coeff_monomial]
  have supp : R.support ⊆ u := by
    intro a ha
    by_contra hn
    exact mem_support_iff.mp ha (by simp [coeff,hn])
  have hzero : R = 0 := by
    obtain ⟨Q,he⟩ := (ker R).mp val
    by_cases hQ : Q = 0
    · simp [he,hQ]
    obtain ⟨q,hq,mq⟩ := Finset.exists_min_image Q.support f (support_nonempty.mpr hQ)
    have hsub : (P*Q).support ⊆ u := he ▸ supp
    have hqt := reduce Q hQ (hsub.trans Finset.sdiff_subset) hq
    exact False.elim <| (Finset.mem_sdiff.mp
      (hsub (initial_product inj ord hp hq mp mq))).2 (Finset.mem_image_of_mem _ hqt)
  intro a ha
  simpa [hzero,show a ∈ u from ha] using (coeff a).symm

private theorem span_nonpivots
    (hker : aeval x P = 0)
    (translate : ∀ a ∈ P.support, ∀ b ∈ t, a + b ∈ s)
    (inj : Injective f) (ord : ∀ a b c, f a < f b → f (a + c) < f (b + c))
    (hp : p ∈ P.support) (mp : ∀ a ∈ P.support, f p ≤ f a) :
    Submodule.span K (mon x '' ↑(s \ t.image (p + ·))) =
      Submodule.span K (mon x '' ↑s) := by
  classical
  let u := s \ t.image (p + ·)
  let U := Submodule.span K (mon x '' ↑u)
  refine le_antisymm
    (Submodule.span_mono (Set.image_mono (by intro j hj; exact (Finset.mem_sdiff.mp hj).1)))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨a,ha,rfl⟩
  change mon x a ∈ U
  by_contra hn
  let bad := s.filter (fun i => mon x i ∉ U)
  obtain ⟨i,hi,maxi⟩ := Finset.exists_max_image bad f ⟨a,Finset.mem_filter.mpr ⟨ha,hn⟩⟩
  obtain ⟨his,hin⟩ := Finset.mem_filter.mp hi
  have pivot : i ∈ t.image (p + ·) := by
    by_contra h
    exact hin (Submodule.subset_span ⟨i,Finset.mem_sdiff.mpr ⟨his,h⟩,rfl⟩)
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp pivot
  have rel : ∑ j ∈ P.support, P.coeff j • mon x (j+b) = 0 := by
    rw [eval_sum] at hker
    simpa only [Finset.sum_mul,smul_mul_assoc,mon_add,zero_mul] using
      congrArg (· * mon x b) hker
  have rest : ∑ j ∈ P.support.erase p, P.coeff j • mon x (j+b) ∈ U := by
    refine U.sum_mem fun j hj => U.smul_mem _ ?_
    obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hj
    by_contra h
    have lt := ord p j b (lt_of_le_of_ne (mp j hm) (fun e => ne (inj e).symm))
    exact lt.not_ge <| maxi _ (Finset.mem_filter.mpr ⟨translate _ hm b hb,h⟩)
  rw [← Finset.add_sum_erase _ _ hp] at rel
  exact hin <| (U.smul_mem_iff (mem_support_iff.mp hp)).mp <|
    (eq_neg_of_add_eq_zero_left rel).symm ▸ U.neg_mem rest

/-- Pivot elimination for translates of one relation. Ties in the additive
weights are resolved lexicographically, preserving the order under translation. -/
theorem pivot_basis
    (hP : P ≠ 0) (ker : ∀ Q, aeval x Q = 0 ↔ P ∣ Q)
    (translate : ∀ a ∈ P.support, ∀ b ∈ t, a + b ∈ s)
    (reduce : ∀ Q ≠ 0, (P * Q).support ⊆ s → Q.support ⊆ t)
    (w : (ι →₀ ℕ) → ℝ) (hw : ∀ a b, w (a+b) = w a + w b) :
    ∃ p ∈ P.support, (∀ a ∈ P.support, w p ≤ w a) ∧
      LinearIndepOn K (mon x) (↑(s \ t.image (p + ·))) ∧
      Submodule.span K (mon x '' ↑(s \ t.image (p + ·))) =
        Submodule.span K (mon x '' ↑s) := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let f : (ι →₀ ℕ) → ℝ ×ₗ Lex (ι →₀ ℕ) := fun i => toLex (w i,toLex i)
  have inj : Injective f := by
    intro a b h
    exact congrArg (fun i => ofLex (ofLex i).2) h
  have ord : ∀ a b c, f a < f b → f (a + c) < f (b + c) := by
    intro a b c h
    simp only [f,Prod.Lex.lt_iff, ofLex_toLex, hw] at h ⊢
    rcases h with lt | ⟨eq,lt⟩
    · exact Or.inl (add_lt_add_left lt _)
    exact Or.inr ⟨by rw [eq],add_lt_add_left lt (toLex c)⟩
  obtain ⟨p,hp,mp⟩ := Finset.exists_min_image P.support f (support_nonempty.mpr hP)
  exact ⟨p,hp,fun a ha => Prod.Lex.monotone_fst _ _ (mp a ha),
    independent_nonpivots ker reduce inj ord hp mp,
    span_nonpivots ((ker P).mpr dvd_rfl) translate inj ord hp mp⟩

/-- The vector of partial degrees of a multivariate polynomial. -/
def degreeBox (P : MvPolynomial ι K) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => P.degreeOf i

omit [DecidableEq ι] in
@[simp] theorem degreeBox_apply (P : MvPolynomial ι K) (i : ι) :
    degreeBox P i = P.degreeOf i := rfl

theorem translated_mem {u : ι →₀ ℕ} {a b : ι →₀ ℕ}
    (ha : a ∈ P.support) (hb : b ∈ Finset.Iic u) :
    a+b ∈ Finset.Iic (degreeBox P + u) := by
  rw [Finset.mem_Iic] at hb ⊢
  exact fun i => Nat.add_le_add (le_degreeOf_of_mem_support _ ha) (hb i)

theorem reduced_mem (u : ι →₀ ℕ) (hP : P ≠ 0) (Q : MvPolynomial ι K) (hQ : Q ≠ 0)
    (h : (P * Q).support ⊆ Finset.Iic (degreeBox P + u)) : Q.support ⊆ Finset.Iic u := by
  intro a ha
  rw [Finset.mem_Iic]
  intro i
  have hd : (P*Q).degreeOf i ≤ (degreeBox P + u) i := by
    rw [degreeOf_eq_sup]
    exact Finset.sup_le fun b hb => (Finset.mem_Iic.mp (h hb)) i
  rw [degreeOf_mul_eq hP hQ,Finsupp.add_apply,degreeBox_apply] at hd
  exact (le_degreeOf_of_mem_support _ ha).trans (Nat.le_of_add_le_add_left hd)

/-- Version of the basis inequality with a finite ambient set of indices,
so that polynomials can be indexed by unrestricted monomials. -/
theorem finite_basis_bound {J : Type} (y : J → L) (s : Finset J)
    (hy : ∀ i ∈ s, y i ∈ D.O) (b : V → Finset J) (sub : ∀ v, b v ⊆ s)
    (li : ∀ v, LinearIndepOn K y ↑(b v))
    (sp : ∀ v, Submodule.span K (y '' ↑(b v)) = Submodule.span K (y '' ↑s)) :
    ∑' v, ∑ i ∈ b v, D.w v (y i) ≤ 0 := by
  classical
  let f := (Subtype.val : ↥s → J)
  let t := fun v => (b v).subtype (· ∈ s)
  have he (v : V) : f '' ↑(t v) = ↑(b v) := by
    ext j
    exact ⟨by rintro ⟨i,hi,rfl⟩; exact Finset.mem_subtype.mp hi,
      fun hj => ⟨⟨j,sub v hj⟩,Finset.mem_subtype.mpr hj,rfl⟩⟩
  have hi (v : V) : LinearIndepOn K (y ∘ f) ↑(t v) := by
    have ho : InjOn (y ∘ f) ↑(t v) := by
      intro i hm j hn h
      exact Subtype.ext ((li v).injOn (Finset.mem_subtype.mp hm) (Finset.mem_subtype.mp hn) h)
    rw [linearIndepOn_iff_image ho, Set.image_comp, he]
    exact (li v).id_image
  have hs (v : V) : Submodule.span K ((y ∘ f) '' ↑(t v)) = Submodule.span K (range (y ∘ f)) := by
    rw [Set.image_comp,he,Set.range_comp]
    exact (congrArg (fun S => Submodule.span K (y '' S)) (show range f = ↑s from
      Subtype.range_coe)).symm ▸ sp v
  have h := D.basis_bound s (y ∘ f) (fun i => hy _ i.property) t hi hs
  have eq (v : V) : ∑ i ∈ t v, D.w v ((y ∘ f) i) = ∑ i ∈ b v, D.w v (y i) := by
    have e := Finset.sum_subtype_eq_sum_filter (s := b v) (p := (· ∈ s)) (fun i => D.w v (y i))
    rw [Finset.filter_true_of_mem (sub v)] at e
    exact e
  simpa only [eq] using h

end Data
end Crossings.Gap

