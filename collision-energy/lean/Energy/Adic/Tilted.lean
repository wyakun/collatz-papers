import Energy.Adic.Conditioning
import Energy.Gaps

/-!
# Identical lists and the tilted law

A second conditioning event asks for the first n gaps themselves to agree.
Its observable is again the common offset. We identify the new list law
and compute its pushforward by the same finite offset formula.
-/

namespace Energy.Adic
open scoped ENNReal
open MeasureTheory PadicInt Finset TaoCollatz
noncomputable section

def cons (e : ℕ) (w : Stream) : Stream
  | 0 => e
  | n+1 => w n

lemma offset_cons (e : ℕ) (w : Stream) :
    2^e * offset (cons e w) = 3 * offset w + 1 := by
  have hu : (2:ℤ_[3])^e * (2:ℤ_[3]).inv ^ e = 1 := by
    rw [mul_comm,← mul_pow,two_unit,one_pow]
  have h (j : ℕ) : 2^e * term (j+1) (cons e w) = 3 * term j w := by
    rw [term,sum_range_succ',show cons e w 0 = e from rfl,
      show (fun k => cons e w (k+1)) = w from rfl,pow_add,term,pow_succ]
    linear_combination ((3:ℤ_[3]) * 3^j * (2:ℤ_[3]).inv ^
      (∑ i ∈ range (j+1), w i)) * hu
  have hg := (offset_hasSum (cons e w)).mul_left ((2:ℤ_[3])^e)
  rw [← hasSum_nat_add_iff' 1, sum_range_one,term,sum_range_one,pow_zero,one_mul,
    show cons e w 0 = e from rfl,hu] at hg
  simp only [h] at hg
  exact sub_eq_iff_eq_add.mp (hg.unique ((offset_hasSum w).mul_left 3))

lemma factor_three (n : ℕ) (x y : ℤ_[3]) :
    toZModPow (n+1) (3*x+1) = toZModPow (n+1) (3*y+1) ↔
      toZModPow n x = toZModPow n y := by
  have h (d : ℕ) (u v : ℤ_[3]) : toZModPow d u = toZModPow d v ↔ (3:ℤ_[3])^d ∣ u-v := by
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton,
      Nat.cast_ofNat]
  rw [h,h,add_sub_add_right_eq_sub,← mul_sub,pow_succ']
  exact mul_dvd_mul_iff_left (by norm_num : (3:ℤ_[3]) ≠ 0)

lemma branch_check (n v : ℕ) (x : ℤ_[3]) :
    toZModPow (n+1) (3*x+1) = ((2*v:ℕ) : ZMod (3^(n+1))) ↔
      v%3=2 ∧ toZModPow n x = (Energy.pre v : ZMod (3^n)) := by
  by_cases h : v%3=2
  · rw [← Energy.pre_eq h,← map_natCast (toZModPow (p := 3) (n+1)),Nat.cast_add,
      Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,factor_three,and_iff_right h,map_natCast]
  simp only [h,false_and,iff_false]
  intro he
  let φ := ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3)
  have hh := congrArg φ he
  rw [map_add,map_mul,map_ofNat,map_one,map_add,map_mul,map_ofNat,map_one,map_natCast] at hh
  have hh' : (1:ZMod 3) = ↑(2*v) := by simpa [show (3:ZMod 3)=0 by decide] using hh
  rw [← Nat.cast_one (R := ZMod 3),ZMod.natCast_eq_natCast_iff] at hh'
  unfold Nat.ModEq at hh'
  omega

lemma cons_check (n j v : ℕ) (w : Stream) :
    observe (n+1) (cons (j+1) w) = (v : ZMod (3^(n+1))) ↔
      (2^j*v)%3=2 ∧ observe n w = (Energy.pre (2^j*v) : ZMod (3^n)) := by
  rw [observe,observe,← branch_check,← offset_cons,map_mul,map_pow,map_ofNat]
  have hu : IsUnit (2:ZMod (3^(n+1))) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (3^(n+1))).mpr (Energy.coprime _)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,
    ← pow_succ', (hu.pow (j+1)).mul_right_inj]

lemma extend_first {n : ℕ} (a : Fin n → ℕ) : ∃ w, first n w = a := by
  refine ⟨fun i => if h : i < n then a ⟨i,h⟩ else 0,?_⟩
  funext i
  rw [first,dite_eq_left i.isLt]

lemma cons_first (n e : ℕ) (w : Stream) :
    first (n+1) (cons e w) = Fin.cons e (first n w) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero]; rfl
  | succ j => rw [Fin.cons_succ]; rfl

def selects (n v : ℕ) (a : Fin n → ℕ) : ℝ := if residue n a = v then 1 else 0

lemma selects_cons (n j v : ℕ) (a : Fin n → ℕ) :
    selects (n+1) v (Fin.cons (j+1) a) =
      if (2^j*v)%3=2 then selects n (Energy.pre (2^j*v)) a else 0 := by
  obtain ⟨w,rfl⟩ := extend_first a
  rw [← cons_first,selects,selects,← offset_mod,← offset_mod]
  have h := cons_check n j v w
  unfold observe at h
  simp only [h,ite_and]

end
end Energy.Adic

namespace Energy.Adic
open scoped ENNReal
open MeasureTheory PadicInt Finset TaoCollatz
noncomputable section

def weight (e : ℕ) : ℝ := if e = 0 then 0 else 3/4^e

lemma weight_nonneg (e : ℕ) : 0 ≤ weight e := by
  unfold weight
  split <;> positivity

lemma weight_sum : HasSum weight 1 := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one, show weight 0 = 0 by rfl,sub_zero]
  convert (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).mul_left
    (3/4) using 1
  · funext i
    simp only [weight,Nat.succ_ne_zero,ite_false,div_pow,one_pow,pow_succ]
    ring
  · norm_num

def tiltedGap : PMF ℕ :=
  ⟨fun e => ENNReal.ofReal (weight e), by
    have h := ENNReal.ofReal_tsum_of_nonneg weight_nonneg weight_sum.summable
    rw [weight_sum.tsum_eq,ENNReal.ofReal_one] at h
    rw [h]
    exact CompleteLattice.summable.hasSum⟩

lemma tilted_apply (e : ℕ) : (tiltedGap e).toReal = weight e :=
  ENNReal.toReal_ofReal (weight_nonneg e)

lemma normalized_square (e : ℕ) :
    tiltedGap e = 3 * (geomHalf e)^2 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (tiltedGap.apply_ne_top _)
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (geomHalf.apply_ne_top e))),tilted_apply,
    ENNReal.toReal_mul,ENNReal.toReal_pow,geomHalf_apply,weight]
  by_cases h : e = 0
  · simp [h]
  simp only [ite_eq_right h, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [← pow_mul,Nat.mul_comm,pow_mul,inv_pow,show (2:ℝ)^2=4 by norm_num,inv_pow,div_eq_mul_inv]

theorem list_square (n : ℕ) (a : Fin n → ℕ) :
    (tiltedGap.iid n) a = 3^n * ((geomHalf.iid n) a)^2 := by
  simp only [PMF.iid_apply_eq_prod,normalized_square,prod_mul_distrib,prod_pow,prod_const,
    card_univ,Fintype.card_fin]

/-- The same finite recursion applies to any law of the positive gaps. -/
theorem iid_expect (p : PMF ℕ) (f : ℕ → Row)
    (hz : (p 0).toReal = 0) (hf : ∀ v, f 0 v = 1)
    (hs : ∀ n v, HasSum (fun j : ℕ =>
      3 * (p (j+1)).toReal * branch (f n) (2^j*v)) (f (n+1) v)) (n v : ℕ) :
    (p.iid n).expect (selects n v) = f n v / 3^n := by
  induction n generalizing v with
  | zero =>
    have : Subsingleton (ZMod (3^0)) := by simp only [pow_zero]; infer_instance
    rw [PMF.expect_iid_zero,selects,ite_eq_left (Subsingleton.elim _ _),hf,pow_zero,div_one]
  | succ n ih =>
    rw [PMF.expect_iid_succ _ _ _ (fun a => by unfold selects; split <;> norm_num)
      (fun a => by unfold selects; split <;> norm_num)]
    apply HasSum.tsum_eq
    rw [← hasSum_nat_add_iff' 1,sum_range_one,hz,zero_mul,sub_zero]
    convert (hs n v).div_const ((3:ℝ)^(n+1)) using 1
    funext j
    simp only [selects_cons,branch]
    by_cases h : (2^j*v)%3 = 2
    · simp only [ite_eq_left h,ih,pow_succ (3:ℝ)]
      ring
    simp [h,PMF.expect]

lemma residue_expect (p : PMF ℕ) (n : ℕ) (z : ZMod (3^n)) :
    (((p.iid n).map (residue n)) z).toReal = (p.iid n).expect (selects n z.val) := by
  rw [PMF.map_apply,PMF.expect,ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun a => ?_
    rw [selects,ZMod.natCast_zmod_val]
    by_cases h : z = residue n a
    · simp [h]
    simp [h,Ne.symm h]
  intro a
  split
  · exact PMF.apply_ne_top _ _
  exact ENNReal.zero_ne_top

theorem tilted_expect (n v : ℕ) :
    (tiltedGap.iid n).expect (selects n v) = tilt n v / 3^n := by
  refine iid_expect tiltedGap tilt (by rw [tilted_apply];rfl) tilt_zero ?_ n v
  intro k i
  simp only [tilted_apply,weight,Nat.succ_ne_zero,ite_false]
  exact tilt_series k i

theorem tilted_law (n : ℕ) (z : ZMod (3^n)) :
    (((tiltedGap.iid n).map (residue n)) z).toReal = tilt n z.val / 3^n := by
  rw [residue_expect, tilted_expect]

end
end Energy.Adic

/-! The law given that both histories have the very same first n gaps. -/

namespace Energy.Adic
open scoped ENNReal
open MeasureTheory PadicInt Finset TaoCollatz
noncomputable section

def identical (n : ℕ) : Set (Stream × Stream) :=
  {w | first n w.1 = first n w.2}

def block (n : ℕ) (a : Fin n → ℕ) :=
  (first n ⁻¹' {a}) ×ˢ (first n ⁻¹' {a})

lemma first_measurable (n : ℕ) : Measurable (first n) := by unfold first; fun_prop

lemma identical_measurable (n : ℕ) : MeasurableSet (identical n) :=
  measurableSet_eq_fun ((first_measurable n).comp measurable_fst)
    ((first_measurable n).comp measurable_snd)

lemma block_law (n : ℕ) (a : Fin n → ℕ) :
    (3:ℝ≥0∞)^n * copies (block n a) = (tiltedGap.iid n) a := by
  rw [block,copies,Measure.prod_prod,← Measure.map_apply (first_measurable n)
    (measurableSet_singleton _),first_law, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _),list_square,sq]

theorem identical_law (n : ℕ) (S : Set (Fin n → ℕ)) :
    (3:ℝ≥0∞)^n * copies (identical n ∩ {w | first n w.1 ∈ S}) =
      (tiltedGap.iid n).toMeasure S := by
  classical
  let R (a : Fin n → ℕ) := if a ∈ S then block n a else ∅
  have h (a : Fin n → ℕ) (w : Stream × Stream) :
      w ∈ R a ↔ a ∈ S ∧ first n w.1 = a ∧ first n w.2 = a := by
    by_cases ha : a ∈ S <;> simp [R,ha,block]
  have hu : identical n ∩ {w | first n w.1 ∈ S} = ⋃ a, R a := by
    ext w
    simp only [Set.mem_inter_iff,Set.mem_iUnion,identical,Set.mem_ofPred_eq,h]
    exact ⟨fun ⟨he,hs⟩ => ⟨_,hs,rfl,he.symm⟩,
      fun ⟨_,hs,h₁,h₂⟩ => ⟨h₁.trans h₂.symm,h₁.symm ▸ hs⟩⟩
  have hd : Pairwise (Function.onFun Disjoint R) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    intro w hx hy
    exact hxy (((h x w).mp hx).2.1.symm.trans ((h y w).mp hy).2.1)
  have hm : ∀ a, MeasurableSet (R a) := by
    intro a
    unfold R
    split
    · have ha := first_measurable n (measurableSet_singleton a)
      exact ha.prod ha
    exact MeasurableSet.empty
  rw [hu,measure_iUnion hd hm,← ENNReal.tsum_mul_left,
    PMF.toMeasure_apply _ (Set.to_countable S).measurableSet]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha,show R a = block n a from ite_eq_left ha,block_law]
  simp [R,ha]

theorem identical_mass (n : ℕ) : copies (identical n) = ((3:ℝ≥0∞)^n)⁻¹ := by
  have h : (3:ℝ≥0∞)^n * copies (identical n) = 1 := by
    simpa using identical_law n Set.univ
  calc
    copies (identical n) = ((3:ℝ≥0∞)^n)⁻¹ * ((3:ℝ≥0∞)^n * copies (identical n)) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel (by positivity) (by finiteness),one_mul]
    _ = _ := by rw [h,mul_one]

lemma first_fst (n : ℕ) : Measurable (fun w : Stream × Stream => first n w.1) :=
  (first_measurable n).comp measurable_fst

theorem conditional_list (n : ℕ) :
    (ProbabilityTheory.cond copies (identical n)).map (fun w => first n w.1) =
      (tiltedGap.iid n).toMeasure := by
  ext S hS
  rw [Measure.map_apply (first_fst n) hS,
    ProbabilityTheory.cond_apply (identical_measurable n),identical_mass,inv_inv]
  exact identical_law n S

lemma identical_marginal {m n : ℕ} (h : m ≤ n) :
    (ProbabilityTheory.cond copies (identical n)).map (fun w => first m w.1) =
      (tiltedGap.iid m).toMeasure := by
  let project := fun a : Fin n → ℕ => a ∘ Fin.castLE h
  have hp : Measurable project := Measurable.of_discrete
  have he : (fun w : Stream × Stream => first m w.1) = project ∘
      (fun w : Stream × Stream => first n w.1) := rfl
  rw [he,← Measure.map_map hp (first_fst n),conditional_list,PMF.toMeasure_map _ _ hp]
  exact congrArg PMF.toMeasure (iid_map_castLE tiltedGap m n h)

theorem identical_projection {m n : ℕ} (h : m ≤ n) (z : ZMod (3^m)) :
    (ProbabilityTheory.cond copies (identical n)).real (hit m {z.val}) =
      tilt m z.val / 3^m := by
  have he : (fun w : Stream × Stream => observe m w.1) =
      residue m ∘ (fun w => first m w.1) := funext fun w => offset_mod w.1 m
  have hm : Measurable (fun w : Stream × Stream => observe m w.1) :=
    (observe_measurable m).comp measurable_fst
  have hh : hit m {z.val} =
      (fun w : Stream × Stream => observe m w.1) ⁻¹' {z} := by
    ext w
    simp only [hit,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff,value,
      observe,(ZMod.val_injective _).eq_iff]
  rw [measureReal_def,hh,← Measure.map_apply hm (measurableSet_singleton _),he,
    ← Measure.map_map (Measurable.of_discrete (f := residue m))
    (first_fst m),identical_marginal h,PMF.toMeasure_map _ _
    Measurable.of_discrete,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    tilted_law]

/-- Both conditioning events use all n=m+d gaps. Only the first m digits
are kept in the observation. -/
theorem comparison (m d : ℕ) :
    (∑ z : ZMod (3^m), |(ProbabilityTheory.cond copies (agree (d+m))).real (hit m {z.val}) -
      (ProbabilityTheory.cond copies (identical (d+m))).real (hit m {z.val})|) / 2 =
        totalVariation m d := by
  simp only [identical_projection (Nat.le_add_left m d)]
  exact conditional_tv m d

end
end Energy.Adic
