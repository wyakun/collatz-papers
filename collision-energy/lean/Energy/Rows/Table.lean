module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# The inverse odd branch on ternary rows

All arguments are natural numbers. The branch value is zero when the odd preimage is absent.
-/

namespace Energy

open Finset Function

def pre (v : ℕ) := 2*(v/3)+1

def branch {R : Type*} [Zero R] (g : ℕ → R) (v : ℕ) := if v%3 = 2 then g (pre v) else 0

def cycleLength (d : ℕ) : ℕ := 3^d * 2

lemma pre_eq {v : ℕ} (h : v%3 = 2) : 3*pre v + 1 = 2*v := by unfold pre;omega

lemma pre_of_row (u : ℕ) : pre (3*u+2) = 2*u+1 := by unfold pre;omega

lemma length_pos (d : ℕ) : 0 < cycleLength d := by unfold cycleLength;positivity

lemma coprime (d : ℕ) : Nat.Coprime 2 (3^d) := (by decide : Nat.Coprime 2 3).pow_right d

lemma cycle_close (d v : ℕ) : 2^cycleLength d*v ≡ v [MOD 3^(d+1)] := by
  have hh := (Nat.ModEq.pow_totient (coprime (d+1))).mul_right v
  rw [Nat.totient_prime_pow_succ Nat.prime_three,one_mul] at hh
  exact hh

variable {R : Type*} {g : ℕ → R} {n d : ℕ}

lemma congr_periodic (hg : Periodic g n) {a b : ℕ} (h : a ≡ b [MOD n]) : g a = g b := by
  rw [← hg.map_mod_nat a,← hg.map_mod_nat b,show a%n = b%n from h]

lemma periodic_mul (hg : Periodic g n) (a : ℕ) : Periodic (fun v => g (a*v)) n := by
  intro v
  exact congr_periodic hg ((show v+n ≡ v [MOD n] from Nat.add_mod_right _ _).mul_left a)

lemma periodic_upgrade (hg : Periodic g n) {m : ℕ} (hm : n ∣ m) : Periodic g m := by
  obtain ⟨k,rfl⟩ := hm
  simpa only [smul_eq_mul,Nat.mul_comm k] using hg.nsmul k

lemma periodic_branch [Zero R] (hg : Periodic g (3^d)) : Periodic (branch g) (3^(d+1)) := by
  intro v
  have he : pre (v+3^(d+1)) = pre v+3^d+3^d := by
    rw [pow_succ]
    unfold pre
    omega
  simp only [branch,he,hg _,show (v+3^(d+1))%3 = v%3 by rw [pow_succ];omega]

lemma closed_branch [Zero R] (hg : Periodic g (3^d)) (v : ℕ) :
    branch g (2^cycleLength d*v) = branch g v :=
  congr_periodic (periodic_branch hg) (cycle_close d v)

end Energy

/-!
# Exact finite computation of the ternary table

The doubling cycle closes after 2 times 3^d steps at level d+1. The finite geometric formula uses rational arithmetic.
-/

namespace Energy

open Finset Function

def term (g : ℕ → ℚ) (v j : ℕ) : ℚ := (1/2)^j * (3/2) * branch g (2^j*v)

def nextRow (d : ℕ) (g : ℕ → ℚ) (v : ℕ) : ℚ :=
  (∑ j ∈ range (cycleLength d), term g v j) / (1-(1/2)^cycleLength d)

def table : ℕ → ℕ → ℚ
  | 0 => fun _ => 1
  | d+1 => nextRow d (table d)

variable {d : ℕ} {g : ℕ → ℚ}

lemma den_pos (d : ℕ) : 0 < 1-(1/2:ℚ)^cycleLength d :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (length_pos d).ne')

lemma term_shift (g : ℕ → ℚ) (v j : ℕ) : term g v (j+1) = (1/2)*term g (2*v) j := by
  rw [term,term,pow_succ,pow_succ,Nat.mul_assoc]
  ring

lemma nextRow_periodic (hg : Periodic g (3^d)) : Periodic (nextRow d g) (3^(d+1)) := by
  intro v
  rw [nextRow,nextRow]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [term,term]
  have he := periodic_mul (periodic_branch hg) (2^j) v
  dsimp only at he
  rw [he]

lemma nextRow_eq (hg : Periodic g (3^d)) (v : ℕ) :
    nextRow d g v = (1/2)*nextRow d g (2*v) + (3/2)*branch g v := by
  have hh := sum_range_sub (term g v) (cycleLength d)
  rw [sum_sub_distrib] at hh
  simp only [term_shift,← mul_sum] at hh
  have he : term g v (cycleLength d) =
      (1/2)^cycleLength d * (3/2) * branch g v := by rw [term,closed_branch hg]
  have hz : term g v 0 = (3/2)*branch g v := by simp [term]
  rw [he,hz] at hh
  have hd := den_pos d
  unfold nextRow
  field_simp
  linarith

theorem table_periodic (d : ℕ) : Periodic (table d) (3^d) := by
  induction d with
  | zero => intro v;rfl
  | succ d ih => exact nextRow_periodic ih

theorem table_eq (d v : ℕ) :
    table (d+1) v = (1/2)*table (d+1) (2*v) + (3/2)*branch (table d) v :=
  nextRow_eq (table_periodic d) v

theorem table_nonneg (d v : ℕ) : 0 ≤ table d v := by
  induction d generalizing v with
  | zero => exact zero_le_one
  | succ d ih =>
    apply div_nonneg _ (den_pos _).le
    apply sum_nonneg
    intro j _
    apply mul_nonneg (by positivity)
    unfold branch
    split
    · exact ih _
    exact le_rfl

end Energy

/-!
# Real densities and the probability per residue

Every real entry is obtained from the corresponding rational value. The counting measure and normalized counting measure differ by 3^d.
-/

namespace Energy

open Finset Function

noncomputable section

def rho (d v : ℕ) : ℝ := table d v

def prob (d v : ℕ) : ℝ := rho d v / 3^d

@[simp] theorem rho_zero (v : ℕ) : rho 0 v = 1 := by simp [rho,table]
@[simp] theorem prob_zero (v : ℕ) : prob 0 v = 1 := by simp [prob]

theorem rho_periodic (d : ℕ) : Periodic (rho d) (3^d) :=
  fun v => congrArg Rat.cast (table_periodic d v)

theorem prob_periodic (d : ℕ) : Periodic (prob d) (3^d) := by
  intro v
  rw [prob,prob,rho_periodic d v]

theorem rho_nonneg (d v : ℕ) : 0 ≤ rho d v := by
  unfold rho
  exact_mod_cast table_nonneg d v

theorem prob_nonneg (d v : ℕ) : 0 ≤ prob d v :=
  div_nonneg (rho_nonneg d v) (by positivity)

theorem rho_eq (d v : ℕ) :
    rho (d+1) v = (1/2)*rho (d+1) (2*v) + (3/2)*branch (rho d) v := by
  have h := congrArg (fun z : ℚ => (z : ℝ)) (table_eq d v)
  by_cases hv : v%3 = 2 <;> simp [rho,branch,hv] at h ⊢ <;> exact h

theorem prob_eq (d v : ℕ) :
    prob (d+1) v = (1/2)*prob (d+1) (2*v) + (1/2)*branch (prob d) v := by
  unfold prob
  rw [rho_eq d v,pow_succ]
  unfold branch
  split <;> ring

theorem rho_unique {d : ℕ} {a b : ℕ → ℝ} (ha : Periodic a (3^(d+1))) (hb : Periodic b (3^(d+1)))
    (he : ∀ v, a v - b v = (1/2)*(a (2*v) - b (2*v))) : a = b := by
  have hu (j v : ℕ) :
      a v-b v = (1/2)^j*(a (2^j*v)-b (2^j*v)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih,he (2^j*v),pow_succ,pow_succ',Nat.mul_assoc]
      ring
  funext v
  have h := hu (cycleLength d) v
  rw [congr_periodic ha (cycle_close d v),congr_periodic hb (cycle_close d v)] at h
  have hp : 0 < 1-(1/2:ℝ)^cycleLength d :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (length_pos d).ne')
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show (1-(1/2:ℝ)^cycleLength d) * (a v-b v) = 0 by linarith)).resolve_left hp.ne')

end

end Energy

/-!
# Summation over ternary residues

Both doubling and the map u ↦ 2u+1 permute all odd moduli used below.
-/

namespace Energy

open Finset Function

variable {d : ℕ} {g : ℕ → ℝ}

lemma congr_double (d a b : ℕ) : 2*a ≡ 2*b [MOD 3^d] ↔ a ≡ b [MOD 3^d] :=
  ⟨Nat.ModEq.cancel_left_of_coprime (coprime d).symm,fun h => h.mul_left 2⟩

lemma congr_affine (d a b c : ℕ) : 2*a+c ≡ 2*b+c [MOD 3^d] ↔ a ≡ b [MOD 3^d] := by
  constructor
  · intro h
    exact (congr_double d a b).mp (Nat.ModEq.add_right_cancel' c h)
  exact fun h => (h.mul_left 2).add_right c

theorem sum_affine (hg : Periodic g (3^d)) (c : ℕ) :
    ∑ i ∈ range (3^d), g (2*i+c) = ∑ i ∈ range (3^d), g i := by
  let f := fun i => (2*i+c)%(3^d)
  let s := range (3^d)
  have hi : Set.InjOn f ↑s := by
    intro a ha b hb he
    exact ((congr_affine d a b c).mp he).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have ht : s.image f ⊆ s := by
    intro i he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hs : s.image f = s := eq_of_subset_of_card_le ht (card_image_of_injOn hi).ge
  calc
    _ = ∑ i ∈ s, g (f i) := sum_congr rfl fun i _ => (hg.map_mod_nat _).symm
    _ = ∑ i ∈ s.image f, g i := (sum_image hi).symm
    _ = _ := by rw [hs]

theorem sum_double (hg : Periodic g (3^d)) :
    ∑ i ∈ range (3^d), g (2*i) = ∑ i ∈ range (3^d), g i := sum_affine hg 0

lemma chunks (m n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m*n), f i = ∑ r ∈ range m, ∑ j ∈ range n, f (r + m*j) := by
  rw [sum_comm (s := range m)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp only [Nat.add_comm (m*n)]

lemma row_sum (g : ℕ → ℝ) (d : ℕ) :
    ∑ i ∈ range (3^(d+1)), branch g i = ∑ j ∈ range (3^d), g (2*j+1) := by
  rw [pow_succ',chunks,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_range_succ,sum_range_zero,zero_add,branch]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_comm 2 (3*j),pre_of_row]
  ring

lemma sum_branch (hg : Periodic g (3^d)) :
    ∑ i ∈ range (3^(d+1)), branch g i = ∑ j ∈ range (3^d), g j :=
  (row_sum g d).trans (sum_affine hg 1)

end Energy

/-!
# Each row has mean one

Summing the two-branch equation uses a permutation for the even term and a bijection on the admissible odd term.
-/

namespace Energy

open Finset Function

noncomputable section

theorem prob_sum (d : ℕ) : ∑ v ∈ range (3^d), prob d v = 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := sum_congr (s₁ := range (3^(d+1))) rfl (fun v _ => prob_eq d v)
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_double (prob_periodic (d+1)),
      sum_branch (prob_periodic d),ih] at h
    linarith

theorem rho_sum (d : ℕ) : ∑ v ∈ range (3^d), rho d v = 3^d := by
  have h := prob_sum d
  simp only [prob,← sum_div,div_eq_iff (by positivity : (3:ℝ)^d ≠ 0),one_mul] at h
  exact h

theorem prob_le (d v : ℕ) : prob d v ≤ 1 := by
  rw [← (prob_periodic d).map_mod_nat v,← prob_sum d]
  exact single_le_sum (fun i _ => prob_nonneg d i) (mem_range.mpr (Nat.mod_lt v (by positivity)))

theorem rho_le (d v : ℕ) : rho d v ≤ 3^d := by
  have h := prob_le d v
  rwa [prob,div_le_one (by positivity : 0 < (3:ℝ)^d)] at h

lemma rho_upgrade {d D : ℕ} (h : d ≤ D) : Periodic (rho d) (3^D) :=
  periodic_upgrade (rho_periodic _) (pow_dvd_pow 3 h)

end

end Energy

/-!
# Tao's geometric recurrence for the Syracuse offset

Use the mass recursion following equation (1.24) of Tao (2022). Its infinite sum is evaluated here from the finite doubling table.
-/

namespace Energy

open Finset Filter Topology Real

noncomputable section

/-- The summand for the geometric variable a = j+1. -/
def geometric (p : ℕ → ℝ) (v j : ℕ) :=
  (1/2:ℝ)^(j+1) * if (2^(j+1)*v)%3 = 1 then p ((2^(j+1)*v-1)/3) else 0

/-- Residue probabilities, evaluated at any nonnegative representative. -/
def offset : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | d+1 => fun v => ∑' j, geometric (offset d) v j

lemma geometric_eq (p : ℕ → ℝ) (v j : ℕ) :
    geometric p v j = (1/2)^(j+1) * branch p (2^j*v) := by
  unfold geometric branch
  rw [pow_succ' (2:ℕ),Nat.mul_assoc]
  have he : (2*(2^j*v))%3 = 1 ↔ (2^j*v)%3 = 2 := by omega
  have hu : (2^j*v)%3 = 2 → (2*(2^j*v)-1)/3 = pre (2^j*v) := by unfold pre;omega
  by_cases h : (2^j*v)%3 = 2
  · rw [ite_eq_left h,ite_eq_left (he.mpr h),hu h]
  rw [ite_eq_right h,ite_eq_right (mt he.mp h)]

lemma geometric_sum (d v n : ℕ) :
    ∑ j ∈ range n, geometric (prob d) v j =
      prob (d+1) v - (1/2)^n*prob (d+1) (2^n*v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,geometric_eq,pow_succ,pow_succ',Nat.mul_assoc,prob_eq d (2^n*v)]
    ring

theorem geometric_hasSum (d v : ℕ) :
    HasSum (geometric (prob d) v) (prob (d+1) v) := by
  have hn (j : ℕ) : 0 ≤ geometric (prob d) v j := by
    unfold geometric
    apply mul_nonneg (by positivity)
    split
    · exact prob_nonneg _ _
    exact le_rfl
  have h : Tendsto (fun n => (1/2)^n*prob (d+1) (2^n*v)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (Eventually.of_forall fun _ => abs_nonneg _)
    refine Eventually.of_forall fun n => ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity) (prob_nonneg _ _))]
    exact mul_le_of_le_one_right (by positivity) (prob_le _ _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  simpa only [geometric_sum,sub_zero] using h.const_sub (prob (d+1) v)

theorem offset_eq (d : ℕ) : offset d = prob d := by
  induction d with
  | zero => funext v;simp [offset]
  | succ d ih =>
    funext v
    rw [offset,ih]
    exact (geometric_hasSum d v).tsum_eq

end

end Energy
