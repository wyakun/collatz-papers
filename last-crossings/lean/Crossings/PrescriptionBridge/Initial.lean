module
public import Crossings.PrescriptionBridge.Main

/-! The prescribed fraction, with one common periodic suffix for all levels. -/
@[expose] public section
noncomputable section
namespace Crossings.PrescriptionBridge
open Function Filter Set Geometry MeasureTheory
open scoped Topology

variable {x : ℕ → ℕ} {l m : ℕ} {F Z : Set ℝ} {U : Ultrafilter ℕ}

variable {z : ℝ}

theorem initial_closed (z : ℝ) : IsClosed (initialClosed z) := by
  unfold initialClosed
  split
  · exact isClosed_empty
  · exact isClosed_Icc

theorem initial_eq (z : ℝ) : initialClosed z ∩ Ioo 0 1 = Ioo 0 1 ∩ Iic z := by
  unfold initialClosed
  split
  · rename_i h
    subst z
    exact Set.ext fun _ => ⟨fun x => x.1.elim,fun y => (y.1.1.not_ge y.2).elim⟩
  · exact Set.ext fun _ => ⟨fun x => ⟨x.2,x.1.2⟩,fun y => ⟨⟨y.1.1.le,y.2⟩,y.1⟩⟩

/-- The first block entirely beyond z starts at the successor of the floor,
even when z is itself a mesh point. The endpoint z = 0 is exceptional. -/
theorem tail_blocks (r : Realized x l m (initialClosed z)) (hz : z ∈ Icc 0 1) (n : ℕ) :
    ∃ j ≤ 4^n, z * duration l n ≤ (l*j:ℕ) ∧ ((l*j:ℕ):ℝ) ≤ z * duration l n + l ∧
      ∀ k, j ≤ k → k < 4^n → word l (step^[l*k] (x n)) = block l m none := by
  by_cases e : z = 0
  · subst z
    refine ⟨0,by simp,by simp,by simp,?_⟩
    intro k _ hk
    rw [r.uses n k hk]
    simp [schedule,touches,initialClosed]
  let j := min (4^n) (idx z n + 1)
  have jf : (idx z n:ℝ) ≤ z * 4^n := Nat.floor_le (mul_nonneg hz.1 (by positivity))
  have fj : z * 4^n < (idx z n:ℝ) + 1 := Nat.lt_floor_add_one _
  have lo : z * 4^n ≤ (j:ℝ) := by
    unfold j
    push_cast
    exact le_min (mul_le_of_le_one_left (by positivity) hz.2) fj.le
  have hi : (j:ℝ) ≤ z * 4^n + 1 := by
    unfold j
    push_cast
    exact (min_le_right _ _).trans (add_le_add_left jf 1)
  refine ⟨j,min_le_left _ _,?_,?_,?_⟩
  · unfold duration
    push_cast
    linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) l)]
  · unfold duration
    push_cast
    linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) l)]
  intro k jk hk
  rw [r.uses n k hk]
  have after : idx z n + 1 ≤ k := by unfold j at jk; omega
  have lt : z * 4^n < (k:ℝ) := fj.trans_le (by exact_mod_cast after)
  have blank : ¬ touches (initialClosed z) n k := by
    rintro ⟨t,ht,le,_⟩
    rw [initialClosed,ite_eq_right e] at ht
    exact lt.not_ge (le.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity)))
  rw [schedule,ite_eq_right blank]

theorem initial_mass (hv : 0 < velocity l m) (hz : z ∈ Icc 0 1) :
    volume.real (level l m '' (Ioo 0 1 ∩ Iic z)) = z * velocity l m * Real.log 2 := by
  change volume.real (levels hv '' (Ioo 0 1 ∩ Iic z)) = _
  rcases hz.2.eq_or_lt with e | lt
  · subst z
    have same : Ioo (0:ℝ) 1 ∩ Iic 1 = Ioo 0 1 :=
      inter_eq_self_of_subset_left fun _ ht => ht.2.le
    rw [same,(levels hv).image_Ioo,
      Real.volume_real_Ioo_of_le ((levels hv).monotone zero_le_one)]
    change level l m 1 - level l m 0 = _
    unfold level
    ring
  · have same : Ioo (0:ℝ) 1 ∩ Iic z = Ioc 0 z := by
      exact Set.ext fun _ => ⟨fun x => ⟨x.1.1,x.2⟩, fun x => ⟨⟨x.1,x.2.trans_lt lt⟩,x.2⟩⟩
    rw [same,(levels hv).image_Ioc,
      Real.volume_real_Ioc_of_le ((levels hv).monotone hz.1)]
    change level l m z - level l m 0 = _
    unfold level
    ring

theorem initial_segment (lp : 0 < l) (h : 1/gamma < (m:ℝ)/l) (upper : (m:ℝ)/l < 1)
    (hz : z ∈ Icc 0 1) : ∃ x : ℕ → ℕ, Initial x l m z := by
  obtain ⟨hl,rise,hv⟩ := slope lp h upper
  obtain ⟨x,r⟩ := realize hl rise (initial_closed z)
  have e {U : Ultrafilter ℕ} (W : Orbit U l x) : Exact W m (Ioo 0 1 ∩ Iic z) := by
    rw [← initial_eq]
    exact r.exact W hl rise hv (initial_closed z)
  refine ⟨x,r,lp,hv,slope_requires_two hl rise,hl,tail_blocks r hz,r.window lp,e,?_⟩
  intro U W
  rw [(e W).survives,initial_mass hv hz]

end Crossings.PrescriptionBridge
