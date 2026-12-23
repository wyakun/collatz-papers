module

public import Collatz.Local.Words
public import Collatz.Local.Charts
public import Mathlib.Topology.Algebra.Order.Polynomial

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open SquareProfile SquareProfile.Condition

/-- Exactly the degree and sign requirements for the original integer polynomial. -/
structure Starts (f : ℤ[X]) : Prop where
  degree : 2 ≤ f.natDegree
  leading : 0 < f.leadingCoeff

def lift2 (f : ℤ[X]) := f.map (Int.castRingHom R)

variable {f : ℤ[X]} {t : ℕ}

lemma degree_lift (f : ℤ[X]) : (lift2 f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom R) Int.cast_injective f

lemma Starts.nonconstant (h : Starts f) : 0 < (lift2 f).natDegree := by
  rw [degree_lift]
  exact lt_of_lt_of_le (by decide) h.degree

lemma eval_cast (A : Type) [CommRing A] (f : ℤ[X]) (m : ℕ) :
    (f.map (Int.castRingHom A)).eval (m:A) = ((f.eval (m:ℤ) : ℤ):A) := by
  simp

lemma Starts.growth (h : Starts f) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^2 / 2 < ((f.eval (m:ℤ) : ℤ):ℝ) := by
  let g := f.map (Int.castRingHom ℝ)
  have he : g.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) Int.cast_injective f
  have hl : 1/2 < g.leadingCoeff := by
    have ha : (1:ℝ) ≤ f.leadingCoeff := by exact_mod_cast (show 1 ≤ f.leadingCoeff from h.leading)
    rw [show g.leadingCoeff = (f.leadingCoeff:ℝ) from
      leadingCoeff_map_of_injective (f := Int.castRingHom ℝ) Int.cast_injective f]
    linarith
  have ht := (tendsTo_atTop_div_nhds_leadingCoeff g).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (Ioi_mem_nhds hl),eventually_ge_atTop 1] with m hm hn
  change 1/2 < g.eval (m:ℝ) / (m:ℝ)^g.natDegree at hm
  rw [he, show g.eval (m:ℝ) = _ from eval_cast ℝ f m] at hm
  have hm' := (lt_div_iff₀ (by positivity)).mp hm
  have hle := pow_le_pow_right₀ (show 1 ≤ (m:ℝ) by exact_mod_cast hn) h.degree
  linarith

theorem Starts.large (h : Starts f) : ∀ᶠ t in atTop,
    ∀ m ∈ block t, (3:ℤ)^t < (f.eval (m:ℤ) : ℤ) := by
  have hd := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.growth
  filter_upwards [hd.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_ge_atTop N)] with t ht hn
  intro m hm
  have hx := (mem_Ico.mp hm).1
  have hm' := hN m (hn.trans hx)
  change (3/4:ℝ)^t < 1/2 at ht
  rw [div_pow, div_lt_iff₀ (by positivity)] at ht
  have hy : (4:ℝ)^t ≤ (m:ℝ)^2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hx) _
  exact_mod_cast (show (3:ℝ)^t < ((f.eval (m:ℤ) : ℤ):ℝ) by linarith)

def mean (f : ℤ[X]) (t : ℕ) (G : ℕ → ℝ) :=
  (∑ m ∈ block t, G ((f.eval (m:ℤ) : ℤ)).toNat) / 2^t

def test (c : Condition) (t y : ℕ) : Prop :=
  match c with
  | high => y < T^[t] y
  | safe => Survives y t

def actual (f : ℤ[X]) (c : Condition) (t : ℕ) :=
  mean f t fun y => if test c t y then 1 else 0

theorem block_avg {F : R → ℝ} (h : Reads t F) :
    (∑ m ∈ block t, F m) / 2^t = avg F t 0 0 := by
  rw [avg_repr h (agree_zero 0 ((2:ℕ)^t)),avg,grid,block,sum_Ico_eq_sum_range,
    show (2:ℕ)^(t+1) - 2^t = 2^t by rw [pow_succ]; omega]
  simp

lemma test_iff {y : ℕ} (hy : 3^t-2^t < y) (ht : 0 < t) (c : Condition) :
    test c t y ↔ event c (bits y t) := by
  cases c with
  | high =>
    rw [test,event,High,ones_bits _ le_rfl]
    exact (sign_test hy ht le_rfl).1
  | safe =>
    rw [test,event,Safe,Survives]
    refine forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hj' => ?_
    obtain ⟨he,_,hne⟩ := sign_test hy hj hj'
    rw [ones_bits y hj', ← he]
    exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hne),le_of_lt⟩

theorem Starts.transfer (h : Starts f) : ∀ᶠ t in atTop, ∀ c,
    actual f c t = massAt (lift2 f) c 0 0 t := by
  filter_upwards [h.large,eventually_gt_atTop 0] with t ht ht' c
  rw [actual,mean,massAt,← block_avg (reads_poly _ _ _)]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hf := ht m hm
  have hn : 0 ≤ (f.eval (m:ℤ) : ℤ) := (by positivity : (0:ℤ) ≤ 3^t).trans hf.le
  have hy : 3^t-2^t < ((f.eval (m:ℤ) : ℤ)).toNat := by
    have hh : 3^t < ((f.eval (m:ℤ) : ℤ)).toNat := by
      exact_mod_cast (show (3:ℤ)^t < (((f.eval (m:ℤ) : ℤ)).toNat:ℤ) by rw [Int.toNat_of_nonneg hn]; exact hf)
    exact lt_of_le_of_lt (Nat.sub_le _ _) hh
  have he : (lift2 f).eval (m:R) = (((f.eval (m:ℤ) : ℤ)).toNat:R) := by
    rw [lift2,eval_cast,← Int.cast_natCast (R := R) ((f.eval (m:ℤ)).toNat),Int.toNat_of_nonneg hn]
  simp only [Function.comp_apply,he,obs,word_nat,test_iff hy ht']

/-- The moment is taken on the same integer block, with no path condition. -/
def moment (f : ℤ[X]) (z : ℝ) (t : ℕ) :=
  mean f t (fun y => z ^ oddCount y t)

def momentAt (g : R[X]) (z : ℝ) (n : ℕ) (x : R) (t : ℕ) :=
  avg (fun y => z^weight (g.eval y) t) t n x

lemma reads_moment (g : R[X]) (z : ℝ) (t : ℕ) :
    Reads t (fun y => z^weight (g.eval y) t) := by
  intro x y h
  simp only [weight,word_iff.mpr (h.eval g)]

theorem Starts.moment (h : Starts f) : ∀ᶠ t in atTop, ∀ z : ℝ,
    Local.moment f z t = momentAt (lift2 f) z 0 0 t := by
  filter_upwards [h.large] with t ht z
  rw [Local.moment, mean, momentAt, ← block_avg (reads_moment _ _ _)]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hf := ht m hm
  have hn : 0 ≤ f.eval (m:ℤ) := (by positivity : (0:ℤ) ≤ 3^t).trans hf.le
  have he : (lift2 f).eval (m:R) = ((f.eval (m:ℤ)).toNat:R) := by
    rw [lift2,eval_cast,← Int.cast_natCast (R := R) ((f.eval (m:ℤ)).toNat),Int.toNat_of_nonneg hn]
  rw [he,weight,word_nat,count,ones_bits _ le_rfl]

end

end Collatz.Local
