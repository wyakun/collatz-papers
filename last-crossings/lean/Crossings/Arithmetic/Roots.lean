module
public import Crossings.Arithmetic.Scaled
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Algebra.Polynomial.Degree.Support

/-! Local root bounds and the relative closedness assertions. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External


variable {d : ℕ}
private theorem la_sum_inf (d : ℕ) (a : ℕ → ℚ) {c : ℝ}
    (h : ∀ i ∈ Finset.range d, localAbs none (a i) ≤ c) :
    localAbs none (∑ i ∈ Finset.range d, a i) ≤ d*c := by
  calc
    _ ≤ ∑ i ∈ Finset.range d, localAbs none (a i) := by
      simp only [localAbs,Rat.cast_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range d, c := Finset.sum_le_sum h
    _ = _ := by simp

private theorem la_sum_fin (p : Nat.Primes) (d : ℕ) (a : ℕ → ℚ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ Finset.range d, localAbs (some p) (a i) ≤ c) :
    localAbs (some p) (∑ i ∈ Finset.range d, a i) ≤ c := by
  induction d with
  | zero => simpa using hc
  | succ d ih =>
    rw [Finset.sum_range_succ]
    exact (la_add _ _ _).trans (max_le
      (ih fun i hi => h i (Finset.range_mono d.le_succ hi))
      (h d (Finset.mem_range.mpr d.lt_succ_self)))

/-- A local Cauchy bound with precisely one Archimedean error. -/
theorem root_local (v : Place) (x : ℚ) (a : ℕ → ℚ) (hd : 0 < d)
    (h : x^d = ∑ i ∈ Finset.range d, a i * x^i) :
    lp v x ≤ (if v = none then log d else 0) + ∑ i ∈ Finset.range d, lp v (a i) := by
  let m := ∑ i ∈ Finset.range d, lp v (a i)
  let b : ℝ := if v = none then log d else 0
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => lp_nonneg _ _
  have hb : 0 ≤ b := by
    unfold b
    split
    · exact log_nonneg (by exact_mod_cast hd)
    · exact le_rfl
  apply lp_le_of_la _ _ (add_nonneg hb hm)
  by_cases e : localAbs v x ≤ 1
  · exact e.trans (one_le_exp (add_nonneg hb hm))
  have he := lt_of_not_ge e
  have ht : 0 < localAbs v x := zero_lt_one.trans he
  let c := exp m * localAbs v x ^ (d-1)
  have key (i : ℕ) (hi : i ∈ Finset.range d) :
      localAbs v (a i * x^i) ≤ c := by
    rw [la_mul,la_pow]
    refine mul_le_mul ((la_lp _ _).trans (exp_le_exp.mpr ?_)) ?_ (pow_nonneg ht.le _) (exp_pos m).le
    · exact Finset.single_le_sum (f := fun j => lp v (a j)) (fun _ _ => lp_nonneg _ _) hi
    · exact pow_le_pow_right₀ he.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  have r : localAbs v x ^ d ≤ exp b * c := by
    rw [← la_pow,h]
    cases v with
    | none =>
      change _ ≤ exp (log d) * c
      rw [exp_log (by exact_mod_cast hd : (0:ℝ) < d)]
      exact la_sum_inf _ _ key
    | some p =>
      change _ ≤ exp 0 * c
      rw [exp_zero,one_mul]
      exact la_sum_fin p _ _ (mul_nonneg (exp_pos m).le (pow_nonneg ht.le _)) key
  apply le_of_mul_le_mul_right _ (pow_pos ht (d-1))
  rw [exp_add,mul_assoc,←pow_succ',Nat.sub_add_cancel hd]
  exact r


theorem root_height (x : ℚ) (a : ℕ → ℚ) (hd : 0 < d)
    (h : x^d = ∑ i ∈ Finset.range d, a i * x^i) :
    ratHeight x ≤ log d + ∑ i ∈ Finset.range d, ratHeight (a i) := by
  obtain ⟨S,hs,hi⟩ := ((height_formula x).and (ev_mem (none : Place))).exists
  rw [← hs]
  refine (Finset.sum_le_sum (fun v (_ : v ∈ S) => root_local v x a hd h)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left hi,Finset.sum_comm]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => part_height_le _ _)

theorem root_tail (S : Finset Place) (hi : none ∈ S) (x : ℚ) (a : ℕ → ℚ) (hd : 0 < d)
    (h : x^d = ∑ i ∈ Finset.range d, a i * x^i) :
    tail S x ≤ ∑ i ∈ Finset.range d, tail S (a i) := by
  have co : ∀ᶠ T : Finset Place in atTop, ∀ i ∈ Finset.range d,
      ∑ v ∈ T \ S, lp v (a i) = tail S (a i) :=
    (eventually_all_finset _).mpr fun i _ => tail_eq _ _
  obtain ⟨T,ht,ca⟩ := ((tail_eq S x).and co).exists
  rw [← ht,← Finset.sum_congr rfl ca,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v hv
  have ne : v ≠ none := by
    rintro rfl
    exact (Finset.mem_sdiff.mp hv).2 hi
  simpa only [ite_eq_right ne,zero_add] using root_local v x a hd h

open Polynomial in
theorem integral_eq {R A : Type*} [CommRing R] [CommRing A] [Nontrivial A] [Algebra R A]
    {x : A} (h : IsIntegral R x) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ → R,
      x^d = ∑ i ∈ Finset.range d, algebraMap R A (a i) * x^i := by
  obtain ⟨p,hp,he⟩ := h
  have eq : (∑ i ∈ Finset.range p.natDegree,
      algebraMap R A (p.coeff i) * x^i) + x^p.natDegree = 0 := by
    have he' := congrArg (aeval x) p.as_sum_range_C_mul_X_pow.symm
    rw [← aeval_def] at he
    rw [he] at he'
    simpa only [map_sum,map_add,Finset.sum_range_succ,map_mul,aeval_C,map_pow,aeval_X,
      hp.coeff_natDegree,map_one,one_mul] using he'
  have hd : 0 < p.natDegree := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at eq
    simp at eq
  refine ⟨p.natDegree,hd,fun i => -p.coeff i,?_⟩
  simp only [map_neg,neg_mul,Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

variable {U : Ultrafilter ℕ}

def seqHom (U : Ultrafilter ℕ) (A : Type*) [CommSemiring A] : (ℕ → A) →+* Ultra U A where
  toFun := seq U
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem seq_sum {ι A : Type*} [CommSemiring A] (S : Finset ι) (f : ι → ℕ → A) :
    seq U (fun n => ∑ i ∈ S, f i n) = ∑ i ∈ S, seq U (f i) := by
  rw [show (fun n => ∑ i ∈ S, f i n) = ∑ i ∈ S, f i from
    funext fun n => (Finset.sum_apply n S f).symm]
  exact map_sum (seqHom U A) f S

theorem seq_prod {ι A : Type*} [CommSemiring A] (S : Finset ι) (f : ι → ℕ → A) :
    seq U (fun n => ∏ i ∈ S, f i n) = ∏ i ∈ S, seq U (f i) := by
  rw [show (fun n => ∏ i ∈ S, f i n) = ∏ i ∈ S, f i from
    funext fun n => (Finset.prod_apply n S f).symm]
  exact map_prod (seqHom U A) f S

namespace Scale
variable (s : Scale U)

theorem transfer_root {x : s.L} {a : ℕ → s.L}
    (h : x^d = ∑ i ∈ Finset.range d, a i * x^i) :
    ∀ᶠ n in (U : Filter ℕ), s.realiz x n ^ d =
      ∑ i ∈ Finset.range d, s.realiz (a i) n * s.realiz x n ^ i := by
  apply seq_eq.mp
  rw [seq_sum (Finset.range d) (fun i n => s.realiz (a i) n * s.realiz x n ^ i)]
  change seq U (s.realiz x) ^ d =
    ∑ i ∈ Finset.range d, seq U (s.realiz (a i)) * seq U (s.realiz x) ^ i
  simp only [seq_realiz]
  simpa using congrArg s.L.subtype h

theorem h_root {x : s.L} {a : ℕ → s.L} (hd : 0 < d)
    (h : x^d = ∑ i ∈ Finset.range d, a i * x^i) :
    s.h x ≤ ∑ i ∈ Finset.range d, s.h (a i) := by
  have g := (s.rate_const (log d)).add (rate_sum (Finset.range d) fun i _ => s.h_spec (a i))
  rw [zero_add] at g
  apply (s.h_spec x).le g
  filter_upwards [s.transfer_root h] with n hn
  exact root_height (s.realiz x n) (fun i => s.realiz (a i) n) hd hn

theorem E_root {x : s.L} {a : ℕ → s.L} (S : Finset Place) (hi : none ∈ S) (hd : 0 < d)
    (h : x^d = ∑ i ∈ Finset.range d, a i * x^i) :
    s.E S x ≤ ∑ i ∈ Finset.range d, s.E S (a i) := by
  apply (s.E_spec S x).le (rate_sum (Finset.range d) fun i _ => s.E_spec S (a i))
  filter_upwards [s.transfer_root h] with n hn
  exact root_tail S hi (s.realiz x n) (fun i => s.realiz (a i) n) hd hn

theorem e_root {x : s.L} {a : ℕ → s.L} (hd : 0 < d)
    (h : x^d = ∑ i ∈ Finset.range d, a i * x^i) :
    s.e x ≤ ∑ i ∈ Finset.range d, s.e (a i) :=
  le_of_tendsto_of_tendsto (s.E_limit x) (tendsto_finsetSum _ fun i _ => s.E_limit (a i))
    ((ev_mem none).mono fun S hS => s.E_root S hS hd h)

theorem integral {x : s.L} (h : IsIntegral s.O x) : x ∈ s.O := by
  obtain ⟨d,hd,a,ha⟩ := integral_eq h
  have g := s.e_root (a := fun i => (a i).val) hd ha
  rw [s.mem_O]
  exact le_antisymm (g.trans_eq (Finset.sum_eq_zero fun i _ => (a i).property)) (s.e_nonneg x)

theorem closed {x : s.L} (h : IsAlgebraic s.K x) : x ∈ s.K := by
  obtain ⟨d,hd,a,ha⟩ := integral_eq (isAlgebraic_iff_isIntegral.mp h)
  have g := s.h_root (a := fun i => (a i).val) hd ha
  rw [s.mem_K]
  exact le_antisymm (g.trans_eq (Finset.sum_eq_zero fun i _ =>
    (s.mem_K _).mp (a i).property)) (s.h_nonneg x)

end Scale
end Crossings.Arithmetic
