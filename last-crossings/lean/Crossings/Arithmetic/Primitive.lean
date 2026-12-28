module
public import Crossings.Arithmetic.Cost

/-! Primitive integral scaling in the rational Subspace Theorem. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External


variable {d : ℕ}

structure Primitive (z : Fin d → ℚ) (c : ℚ) (X : Fin d → ℤ) : Prop where
  nz : c ≠ 0
  entries : ∀ i, c * z i = X i
  unit : ∀ p : Nat.Primes, ∃ i, ¬ (p.val:ℤ) ∣ X i

private theorem clear_den (z : Fin d → ℚ) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ X : Fin d → ℤ, ∀ i, c * z i = X i := by
  let m := ∏ i, (z i).den
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (z i).den_ne_zero
  refine ⟨m, by exact_mod_cast hm, ?_⟩
  have ex (i) : ∃ X : ℤ, (m:ℚ) * z i = X := by
    obtain ⟨t,ht⟩ := Finset.dvd_prod_of_mem (fun i => (z i).den) (Finset.mem_univ i)
    refine ⟨t * (z i).num,?_⟩
    have h : m = (z i).den * t := ht
    rw [h,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm _ (t:ℚ),mul_assoc,
      Rat.den_mul_eq_num]
  choose X hx using ex
  exact ⟨X,hx⟩

theorem exists_primitive [Nonempty (Fin d)] {z : Fin d → ℚ} (hz : ∀ i, z i ≠ 0) :
    ∃ c X, Primitive z c X := by
  classical
  obtain ⟨i⟩ := ‹Nonempty (Fin d)›
  let good := fun n : ℕ => ∃ (c : ℚ) (X : Fin d → ℤ), c ≠ 0 ∧
    (∀ i, c * z i = X i) ∧ (X i).natAbs = n
  obtain ⟨a,ha,Y,e⟩ := clear_den z
  have ex : ∃ n, good n := ⟨_,a,Y,ha,e,rfl⟩
  obtain ⟨c,X,hc,hx,h⟩ := Nat.find_spec ex
  refine ⟨c,X,hc,hx,?_⟩
  intro p
  by_contra! bad
  have hp : (p.val:ℚ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have good' : good (X i / (p.val:ℤ)).natAbs := by
    refine ⟨c / p.val,fun j => X j / (p.val:ℤ),div_ne_zero hc hp,?_,rfl⟩
    intro j
    rw [div_mul_eq_mul_div,hx,Int.cast_div_charZero (bad j),Int.cast_natCast]
  have hmin := Nat.find_min' ex good'
  have b : X i ≠ 0 := by
    intro k
    exact mul_ne_zero hc (hz i) ((hx i).trans (by simp [k]))
  rw [← h,Int.natAbs_ediv_of_dvd (bad i),Int.natAbs_natCast] at hmin
  exact (Nat.div_lt_self (Int.natAbs_pos.mpr b) p.property.one_lt).not_ge hmin

namespace Primitive
variable [Nonempty (Fin d)] {z : Fin d → ℚ} {c : ℚ} {X : Fin d → ℤ} (h : Primitive z c X)
include h

theorem max_log (p : Nat.Primes) (hz : ∀ i, z i ≠ 0) : topLog (some p) z = -lv (some p) c := by
  have t (i) : lv (some p) c + lv (some p) (z i) = lv (some p) (X i) := by
    rw [← lv_mul _ h.nz (hz i),h.entries]
  apply le_antisymm
  · apply top_le
    intro i
    linarith [t i,lv_int p (X i)]
  · obtain ⟨i,hi⟩ := h.unit p
    let _ := Fact.mk p.property
    have b : lv (some p) (X i) = 0 := by
      rw [lv,localAbs,(padicNorm.int_eq_one_iff _).mpr hi,Rat.cast_one,log_one]
    exact le_trans (by linarith [t i] : -lv (some p) c ≤ lv (some p) (z i)) (lv_top _ z i)

theorem cost_primitive (hz : ∀ i, z i ≠ 0) (S : Finset Place) (hi : none ∈ S) :
    cost S z = ∑ v ∈ S, lv v c := by
  obtain ⟨T,a,b,e⟩ := ((cost_eq S z).and
    ((product_formula c).and (eventually_ge_atTop S))).exists
  have u : (∑ v ∈ T \ S, topLog v z) = -∑ v ∈ T \ S, lv v c := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    rintro (_|p) hv
    · exact ((Finset.mem_sdiff.mp hv).2 hi).elim
    · exact h.max_log p hz
  rw [← a,u]
  have w := Finset.sum_sdiff e (f := fun v => lv v c)
  linarith

theorem norm_bound (hz : ∀ i, z i ≠ 0) :
    0 < supHeight X ∧ log (supHeight X) ≤ 2 * ∑ i, ratHeight (z i) := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (fun i => (X i).natAbs)
  have hs : supHeight X = |(X i:ℝ)| := by
    rw [supHeight,hi]
    simp
  have h0 : (X i:ℚ) ≠ 0 := by rw [← h.entries]; exact mul_ne_zero h.nz (hz i)
  have pc : lv none c ≤ ∑ i, ratHeight (z i) := by
    have g := h.cost_primitive hz {none} (Finset.mem_singleton_self _)
    rw [Finset.sum_singleton] at g
    rw [← g]
    exact (cost_upper _ z).trans (Finset.sum_le_sum fun _ _ => tail_le _ _)
  have v : lv none (z i) ≤ ∑ i, ratHeight (z i) :=
    (lv_le _ _).trans (Finset.single_le_sum (f := fun j => ratHeight (z j))
      (fun _ _ => ht_nonneg _) (Finset.mem_univ i))
  rw [hs]
  have h1 : (X i:ℝ) ≠ 0 := by exact_mod_cast h0
  refine ⟨abs_pos.mpr h1,?_⟩
  have hl : log |(X i:ℝ)| = lv none (X i) := by simp [lv,localAbs]
  rw [hl,← h.entries,lv_mul none h.nz (hz i),two_mul]
  exact add_le_add pc v

end Primitive

def qForm (a z : Fin d → ℚ) := ∑ i, a i * z i

theorem Primitive.ev {z : Fin d → ℚ} {c : ℚ} {X : Fin d → ℤ}
    (h : Primitive z c X) (a : Fin d → ℚ) :
    evalForm a X = c * qForm a z := by
  simp only [evalForm,qForm,← h.entries,Finset.mul_sum,mul_left_comm c]

theorem Primitive.formula [Nonempty (Fin d)] {z : Fin d → ℚ} {c : ℚ} {X : Fin d → ℤ}
    (h : Primitive z c X) (S : Finset Place) (hi : none ∈ S) (L : Forms d)
    (hz : ∀ i, z i ≠ 0) (hn : ∀ v ∈ S, ∀ j, qForm (L v j) z ≠ 0) :
    localProduct S L X = exp (d * cost S z + ∑ v ∈ S, ∑ i, lv v (qForm (L v i) z)) := by
  rw [localProduct,h.cost_primitive hz S hi,Finset.mul_sum,← Finset.sum_add_distrib,exp_sum]
  apply Finset.prod_congr rfl
  intro v hv
  rw [show (d:ℝ) * lv v c = ∑ _i : Fin d, lv v c by simp,
    ← Finset.sum_add_distrib,exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [h.ev,← lv_mul _ h.nz (hn v hv i),lv,exp_log (la_pos _ (mul_ne_zero h.nz (hn v hv i)))]

end Crossings.Arithmetic
