module
public import Crossings.Finite.Minimum
public import Mathlib.Data.Fintype.Pigeonhole

/-! Theorem 6.1, fixed positive tolerance. Two close dates already
give a three-term linear relation using only integer coefficients.
In particular, the prime list and parameter set may both be empty. -/
@[expose] public section
noncomputable section
namespace Crossings.Finite
open Finset Filter Function Geometry
open scoped Classical Topology

variable {C : Format} {k n : ℕ} {β h : ℝ} {P : Finset ℂ}

/-- The all-odd word gives the largest possible intercept. -/
theorem intercept_add_two_pow_le (n x : ℕ) :
    intercept n (word n x) + 2^n ≤ 3^n := by
  induction n generalizing x with
  | zero => simp [intercept]
  | succ n ih =>
    rw [intercept,tail_word,pow_succ,pow_succ]
    have head : (word (n+1) x 0).val ≤ 1 := Nat.le_of_lt_succ (Fin.isLt _)
    have term : 3^ones (word n (step x)) * (word (n+1) x 0).val ≤ 3^n :=
      (Nat.mul_le_mul_left _ head).trans (by
        rw [mul_one]
        exact pow_le_pow_right₀ (by decide) (ones_le _ _))
    have := ih (step x)
    omega

private theorem ht_le_of_le_three_pow {a : ℕ} (ha : a ≤ 3^n) :
    ratHeight (a:ℚ) ≤ n * Real.log 3 := by
  rcases Nat.eq_zero_or_pos a with rfl|p
  · simpa using mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) log_three_pos.le
  rw [Arithmetic.ht_nat,← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast ha)

/-- Encode a relation between two slots with all prime exponents zero.
A zero constant coefficient simply pads the test. -/
theorem three_term_test (hd : 0 < C.d) (hm : 3 ≤ C.M) (l r : Fin k)
    {a b c : ℕ} (ha : ratHeight (a:ℚ) ≤ h) (hb : ratHeight (b:ℚ) ≤ h)
    (hc : ratHeight (c:ℚ) ≤ h) :
    ∃ T : Test C.d C.M C.P (Fin k), T.admits P h ∧ ∀ Y, T.value Y =
      (a:ℂ) * Y r - (b:ℂ) * Y l - c := by
  let j₀ : Fin C.M := ⟨0,by omega⟩
  let j₁ : Fin C.M := ⟨1,by omega⟩
  let j₂ : Fin C.M := ⟨2,by omega⟩
  let t : Fin C.d := ⟨0,hd⟩
  have n01 : j₀ ≠ j₁ := by simp [j₀,j₁]
  have n02 : j₀ ≠ j₂ := by simp [j₀,j₂]
  have n12 : j₁ ≠ j₂ := by simp [j₁,j₂]
  let T : Test C.d C.M C.P (Fin k) := {
    c := fun j => if j=j₀ then a else if j=j₁ then -(b:ℚ) else if j=j₂ then -(c:ℚ) else 0
    exp := fun _ _ => 0
    par := fun _ _ => 1
    var := fun j s => if j=j₀ ∧ s=t then some r else
      if j=j₁ ∧ s=t then some l else none }
  have hp := (Arithmetic.ht_nonneg a).trans ha
  refine ⟨T,⟨?_,fun _ _ => Or.inl rfl⟩,?_⟩
  · intro j
    dsimp [T]
    split_ifs <;> simp [hp,ha,hb,hc]
  · intro Y
    unfold Test.value
    rw [← sum_subset (s₁:={j₀,j₁,j₂}) (subset_univ _) (by
      intro j _ hj
      simp only [mem_insert,mem_singleton,not_or] at hj
      simp [T,hj.1,hj.2.1,hj.2.2])]
    rw [sum_insert (by simp [n01,n02]),sum_insert (by simpa using n12),sum_singleton]
    have vp (w : Fin k) : (∏ s, (if s=t then some w else none).elim (1:ℂ) Y) = Y w := by
      simp [apply_ite (fun z => Option.elim z (1:ℂ) Y)]
    simp only [T,n01,n02,n12,n01.symm,n02.symm,n12.symm,ite_true,ite_false,
      eq_self,true_and,false_and,Rat.cast_natCast,Rat.cast_neg,zpow_zero,
      prod_const_one,Option.elim_none,vp]
    ring

/-- A short piece of the actual trajectory obstructs passage, without
using either the reverse-prefix tests or any common parameters. -/
theorem bad_of_short_gap (hd : 0 < C.d) (hm : 3 ≤ C.M) (x : ℕ)
    (j : Fin k → ℕ) {l r : Fin k} (lt : j l < j r)
    (cost : ((j r - j l : ℕ):ℝ) * Real.log 3 ≤ h) :
    Bad C.d C.M C.P P h (states (shortcut x ∘ j)) := by
  let d := j r - j l
  let w := word d (step^[j l] x)
  have ha : 2^d ≤ 3^d := Nat.pow_le_pow_left (by decide) _
  have hb : 3^ones w ≤ 3^d := pow_le_pow_right₀ (by decide) (ones_le _ _)
  have hc : intercept d w ≤ 3^d := (Nat.le_add_right _ _).trans
    (intercept_add_two_pow_le d (step^[j l] x))
  obtain ⟨T,adm,ev⟩ := three_term_test (P:=P) hd hm l r
    ((ht_le_of_le_three_pow ha).trans cost) ((ht_le_of_le_three_pow hb).trans cost)
    ((ht_le_of_le_three_pow hc).trans cost)
  let Y := states (shortcut x ∘ j)
  have eq : ((2^d:ℕ):ℂ) * Y r = ((3^ones w:ℕ):ℂ) * Y l + (intercept d w:ℂ) := by
    have e := affine_word d (step^[j l] x)
    rw [← iterate_add_apply,show d + j l = j r from Nat.sub_add_cancel lt.le] at e
    change ((2^d:ℕ):ℂ) * (step^[j r] x:ℂ) =
      ((3^ones w:ℕ):ℂ) * (step^[j l] x:ℂ) + (intercept d w:ℂ)
    exact_mod_cast e
  have ne : l ≠ r := fun e => lt.ne (congrArg j e)
  refine ⟨T,adm,?_,fun i => if i=r then Y r + 1 else Y i,?_⟩
  · change T.value Y = 0
    rw [ev,eq]
    ring
  · rw [ev,ite_eq_left rfl,ite_eq_right ne,mul_add,mul_one,eq]
    have hn : ((2^d:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    convert hn using 1
    ring

/-- Place the dates in k−1 equal subintervals of [0,n). The strict
bound is equivalent to a gap at most (n−1)/(k−1) in integer dates. -/
theorem short_date_gap (hk : 1 < k) {j : Fin k → ℕ} (inj : Injective j)
    (inside : ∀ i, j i < n) :
    ∃ l r, j l < j r ∧ (j r - j l) * (k-1) < n := by
  have pn : 0 < n := (Nat.zero_le _).trans_lt (inside ⟨0,by omega⟩)
  let block (i : Fin k) : Fin (k-1) :=
    ⟨j i * (k-1) / n,(Nat.div_lt_iff_lt_mul pn).mpr (by
      rw [mul_comm (k-1)]
      exact Nat.mul_lt_mul_of_pos_right (inside i) (by omega))⟩
  obtain ⟨l,r,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt block (by simp; omega)
  have near (u v : Fin k) (eq : block u = block v) : (j v - j u) * (k-1) < n := by
    have he : j u * (k-1) / n = j v * (k-1) / n := congrArg Fin.val eq
    have hu := Nat.mod_add_div (j u * (k-1)) n
    rw [he] at hu
    have hv := Nat.mod_add_div (j v * (k-1)) n
    have m := Nat.mod_lt (j v * (k-1)) pn
    rw [Nat.sub_mul]
    omega
  rcases lt_or_gt_of_ne (inj.ne ne) with lt|lt
  · exact ⟨l,r,lt,near l r e⟩
  · exact ⟨r,l,lt,near r l e.symm⟩

variable (mode : Mode) (hd : 0 < C.d) (hm : 3 ≤ C.M)

include hd hm

/-- For every one of the three counting conventions, every individual
parameter list gives zero once (k−1)β ≥ log 3. -/
theorem Mode.arity_zero_three {u : ℕ} {a b : ℝ} (band : Band u n a b) (hb : 0 < β)
    (enough : Real.log 3 ≤ ((k-1 : ℕ) : ℝ) * β) (P : Finset ℂ) :
    mode.count k C u n a b β P = 0 := by
  have hk : 1 < k := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_mul] at enough
    exact log_three_pos.not_ge enough
  apply Nat.eq_zero_of_le_zero
  refine (mode.sandwich k C P band hb.le).2.trans (Nat.le_of_eq ?_)
  rw [exactCount,number,card_eq_zero,eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hv,ex⟩ := mem_filter.mp hv
  let j := fun i => hits u n (v i)
  have inside (i : Fin k) : j i < n := by
    obtain ⟨lo,hi⟩ := mem_levels.mp (mem_tuples.mp hv i)
    exact hits_lt (band.1.trans lo.le) (hi.trans_le band.2.2)
  obtain ⟨l,r,lt,gap⟩ := short_date_gap hk ex.2.1 inside
  apply ex.2.2
  apply bad_of_short_gap hd hm u j lt
  calc
    _ ≤ ((j r - j l : ℕ):ℝ) * (((k-1 : ℕ):ℝ) * β) :=
      mul_le_mul_of_nonneg_left enough (by positivity)
    _ = β * (((j r - j l) * (k-1) : ℕ):ℝ) := by rw [Nat.cast_mul]; ring
    _ ≤ β * n := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr gap.le) hb.le

/-- The finite minimum vanishes for every parameter budget, including zero. -/
theorem Mode.arity_best_zero_three {u : ℕ} {a b : ℝ} (band : Band u n a b) (hb : 0 < β)
    (enough : Real.log 3 ≤ ((k-1 : ℕ) : ℝ) * β) (s : ℕ) :
    best s (mode.count k C u n a b β) = 0 := by
  obtain ⟨P,_,e⟩ := best_attained s (mode.count k C u n a b β)
  exact e.symm.trans (mode.arity_zero_three hd hm band hb enough P)

variable {U : Ultrafilter ℕ} {x N : ℕ → ℕ} {a b : ℕ → ℝ}
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))

include band

/-- The fixed-tolerance ultralimit only requires valid bands eventually. -/
theorem Mode.arity_F_zero_three (hb : 0 < β)
    (enough : Real.log 3 ≤ ((k-1 : ℕ) : ℝ) * β) (s : ℕ) :
    mode.F U k C x N a b s β = 0 := by
  unfold Mode.F
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [band] with i hi
  simp [Mode.rate,mode.arity_best_zero_three hd hm hi hb enough]

/-- At fixed positive tolerance, increasing the arity gives eventual
vanishing even if the parameter budget depends on the arity. -/
theorem Mode.reverse_arity_three (p : ℕ → ℕ) :
    ∀ β : ℝ, 0 < β → ∀ᶠ k in atTop, mode.F U k C x N a b (p k) β = 0 := by
  intro β hb
  obtain ⟨L,hL⟩ := (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Real.log 3 / β))).exists
  filter_upwards [eventually_gt_atTop L] with k hk
  apply mode.arity_F_zero_three hd hm band hb _ (p k)
  exact ((div_le_iff₀ hb).mp hL).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show L ≤ k-1 by omega)) hb.le)

/-- In reverse order, both the raw count densities and their k-th
roots converge to zero as the positive tolerance decreases to zero. -/
theorem Mode.reverse_arity_limits_three (p : ℕ → ℕ) :
    Tendsto (fun β => limUnder atTop (fun k => mode.F U k C x N a b (p k) β))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β => limUnder atTop
      (fun k => (mode.F U k C x N a b (p k) β) ^ (k:ℝ)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hb
    have t : Tendsto (fun k => mode.F U k C x N a b (p k) β) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((mode.reverse_arity_three hd hm band p β hb).mono
        fun _ h => h.symm)
    exact t.limUnder_eq.symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hb
    have t : Tendsto (fun k => (mode.F U k C x N a b (p k) β) ^ (k:ℝ)⁻¹)
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mode.reverse_arity_three hd hm band p β hb,eventually_gt_atTop 0]
        with k e hk
      rw [e,Real.zero_rpow (by positivity)]
    exact t.limUnder_eq.symm

end Crossings.Finite
