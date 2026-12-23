module

public import Collatz.Polynomial.Lower

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

variable {K c e k t : ℕ} {f : R[X]} {a : R} {r : ℝ}

def CostBound (r : ℝ) (P : ℕ → ℝ) :=
  ∃ C > 0, ∀ᶠ t : ℕ in atTop, P t ≤ C * exp (-(t:ℝ)*r)

lemma CostBound.add {P Q : ℕ → ℝ} (hp : CostBound r P) (hq : CostBound r Q) :
    CostBound r (fun t => P t + Q t) := by
  obtain ⟨A,hA,ha⟩ := hp
  obtain ⟨B,hB,hb⟩ := hq
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with t ht hu
  rw [add_mul]
  exact add_le_add ht hu

theorem dyadic_upper (hf : 0 < f.natDegree) (a : R) (t b : ℕ)
    (hr : r ≤ kappa f a) :
    (1:ℝ)/2^(t/mult f a-b) ≤ 2^(b+1) * exp (-(t:ℝ)*r) := by
  have hm := mult_pos hf a
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.lt_mul_div_succ t hm).le : (t:ℝ) ≤ ↑(mult f a * (t/mult f a+1):ℕ)) (kappa_pos hf a).le
  rw [Nat.cast_mul,mul_comm (mult f a:ℝ),mul_assoc,kappa_mul hf,Nat.cast_add,Nat.cast_one] at ht
  have he : ((t/mult f a:ℕ):ℝ) ≤ ((t/mult f a-b:ℕ):ℝ)+b := by
    exact_mod_cast (show t / mult f a ≤ t / mult f a-b+b by omega)
  rw [cost_eq,← exp_cost,← exp_add,exp_le_exp,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) t),ht,
    mul_le_mul_of_nonneg_right he (log_pos (by norm_num : (1:ℝ)<2)).le]

lemma Charts.bound_empty (hc : Charts f a K c e) (hf : 0 < f.natDegree)
    (hem : ¬(regularSet f).Nonempty) (hr : r ≤ kappa f a) :
    CostBound r (massAt f safe K a) := by
  let b := c+2*e+1
  have hm := mult_pos hf a
  refine ⟨2^(b+1),by positivity,?_⟩
  filter_upwards [(Nat.tendsto_div_const_atTop hm.ne').eventually
    (eventually_ge_atTop (K+b))] with t ht
  refine le_trans (hc.empty_upper hem (show K ≤ t/mult f a-b by omega) ?_)
    (dyadic_upper hf a t b hr)
  change mult f a * (t/mult f a-b) + b ≤ t
  have hb : b ≤ mult f a * b := Nat.le_mul_of_pos_left b hm
  calc
    _ ≤ mult f a * (t/mult f a-b) + mult f a*b := Nat.add_le_add_left hb _
    _ = mult f a*(t/mult f a) := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    _ ≤ _ := Nat.mul_div_le _ _

theorem no_regular_order (hf : 0 < f.natDegree) (hem : ¬(regularSet f).Nonempty)
    (ha : (active f).Nonempty) :
    SameOrder (massAt f safe 0 0) (fun t => exp (-(t:ℝ) * sInf (kappa f '' active f))) := by
  let r := sInf (kappa f '' active f)
  have H : IsLeast (kappa f '' active f) r :=
    finite_least ((active_finite hf).image _) (ha.image _)
  have hu : CostBound r (massAt f safe 0 0) := by
    apply mass_subdivide (fun h1 h2 => CostBound.add h1 h2)
    intro a
    by_cases hx : Admissible (f.eval a)
    · have ha' : a ∈ active f := ⟨Classical.byContradiction fun h => hem ⟨a,h,hx⟩,hx⟩
      obtain ⟨K,c,e,hc⟩ := charts hf a
      exact ⟨K,hc.bound_empty hf hem (H.2 ⟨a,ha',rfl⟩)⟩
    obtain ⟨n,hn⟩ := nonadmissible hx
    refine ⟨n,1,zero_lt_one,?_⟩
    filter_upwards [hn] with t ht
    rw [ht]
    positivity
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨a,hact,he⟩ := H.1
  refine ⟨1/2,C,by norm_num,hC,?_⟩
  filter_upwards [h,critical_lower hf hact.2] with t ht hL
  rw [exp_sub,exp_log (by norm_num),he] at hL
  exact ⟨exp_pos _,by convert hL using 1; ring,ht⟩

theorem no_regular {p : ℤ[X]} (hp : Starts p)
    (hem : ¬(regularSet (lift2 p)).Nonempty) (ha : (active (lift2 p)).Nonempty) :
    SameOrder (actual p safe)
      (fun t => exp (-(t:ℝ) * sInf (kappa (lift2 p) '' active (lift2 p)))) := by
  obtain ⟨A,B,hA,hB,h⟩ := no_regular_order hp.nonconstant hem ha
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [h,hp.transfer] with t ht he
  rw [he safe]
  exact ht

theorem eventually_zero {p : ℤ[X]} (hp : Starts p)
    (hem : ¬(regularSet (lift2 p)).Nonempty) (ha : ¬(active (lift2 p)).Nonempty) :
    ∀ᶠ t in atTop, actual p safe t = 0 := by
  have hz : ∀ᶠ t in atTop, massAt (lift2 p) safe 0 0 t = 0 := by
    apply mass_subdivide (G := fun g => ∀ᶠ t in atTop, g t = 0)
    · intro u v hu hv
      filter_upwards [hu,hv] with t ht ht'
      rw [ht,ht',add_zero]
    intro a
    apply nonadmissible
    intro h
    by_cases hh : a ∈ Critical (lift2 p)
    · exact ha ⟨a,hh,h⟩
    exact hem ⟨a,hh,h⟩
  filter_upwards [hp.transfer,hz] with t ht he
  rw [ht safe,he]

end

end Collatz.Local
