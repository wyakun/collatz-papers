module

public import Collatz.Reversal.Tail
public import Collatz.Bridge.Endpoints
public import Collatz.SquareProfile.Limit

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {u q : ℝ} {n : ℕ}

/-- Mass of positive paths ending strictly below u, including the empty word. -/
def upto (q u : ℝ) (n : ℕ) := law q n fun w => standard.Up w ∧ standard.rise w < u

def decline (q : ℝ) (n : ℕ) := law q n standard.flip.Up

/-- Limiting probability of staying negative at all positive times. -/
def noRise (q : ℝ) := (1-q) * psi q slope

lemma noRise_pos (hq : Bias q) (hl : q < slope) : 0 < noRise q :=
  mul_pos hq.compl.1 (psi_pos hq hl slope_bias.1)

lemma flip_rise (w : Word) : standard.flip.rise w = -standard.rise w := by
  simp [standard,Line.flip,rise]

lemma below_iff (w : Bits n) (u : ℝ) :
    Below u w ↔ standard.flip.Stays u (List.ofFn w) := by
  constructor
  · intro h a b he
    have hl : a.length ≤ n := by
      have : a.length + b.length = n := by rw [← List.length_append,← he,List.length_ofFn]
      omega
    have hw := rise_take standard w a.length hl
    rw [he,List.take_left] at hw
    rw [flip_rise,hw]
    exact sub_pos.mpr (h _ hl)
  intro h i hi
  have hs := h _ _ (List.take_append_drop i _).symm
  rw [flip_rise,rise_take standard _ _ hi] at hs
  exact sub_pos.mp hs

lemma decline_step (q : ℝ) (n : ℕ) : decline q (n+1) = (1-q)*avoid q slope n := by
  have hT (w : Word) : ¬standard.flip.Up (true :: w) := by
    intro h
    have hh := h [true] w rfl (by simp)
    simp [standard,Line.flip,rise] at hh
    linarith [slope_bias.2]
  have hF (w : Word) : standard.flip.Up (false :: w) ↔ standard.flip.Stays slope w := by
    have he : standard.flip.rise [false] = Rates.slope := by simp [standard,Line.flip,rise]
    constructor
    · intro h a b hw
      have hp := h ([false]++a) b (by simp [hw]) (by simp)
      rwa [rise_append,he] at hp
    intro h a b hw ha
    cases a with
    | nil => contradiction
    | cons v a =>
      obtain ⟨rfl,he'⟩ := List.cons.inj hw
      change 0 < standard.flip.rise ([false]++a)
      rw [rise_append,he]
      exact h a b he'
  rw [decline,law_prob,prob_step]
  simp only [ofFn_start,hT,hF,← below_iff]
  rw [prob_empty q (fun _ h => h),mul_zero,zero_add]
  rfl

lemma decline_bounds (hq : Bias q) (n : ℕ) : noRise q ≤ decline q n ∧ decline q n ≤ 1 := by
  have h₁ : ∀ m, decline q m ≤ 1 := by
    intro m
    rw [decline,law_prob]
    exact prob_le_one hq _
  refine ⟨?_,h₁ n⟩
  cases n with
  | zero =>
    have he : decline q 0 = 1 := by
      have h : ∀ w ∈ bag 0, standard.flip.Up w := by
        intro w hw
        rw [mem_bag,List.length_eq_zero_iff] at hw
        subst w
        intro a b he ha
        simp [ha] at he
      have he : bag 0 = {[]} := by ext; simp
      rw [decline,law,filter_true_of_mem h,he]
      simp [weight]
    rw [he]
    exact (mul_le_of_le_one_right hq.compl.1.le (psi_bounds hq _).2).trans hq.compl.2.le
  | succ n =>
    rw [decline_step]
    exact mul_le_mul_of_nonneg_left (ciInf_le (avoid_bdd hq _) n) hq.compl.1.le

lemma decline_limit (hq : Bias q) : Tendsto (decline q) atTop (𝓝 (noRise q)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [decline_step,noRise] using (psi_limit hq slope).const_mul (1-q)

lemma upto_flip (q u : ℝ) (n : ℕ) :
    upto q u n = law q n (fun w => standard.flip.Down w ∧ 0 < u+standard.flip.rise w) := by
  rw [upto,law,law]
  symm
  apply sum_nbij' List.reverse List.reverse
  · intro w hw
    simp only [mem_filter,mem_bag,List.length_reverse] at hw ⊢
    rw [← standard.flip_twice,up_reverse,rise_flip]
    exact ⟨hw.1,hw.2.1,by linarith [hw.2.2]⟩
  · intro w hw
    simp only [mem_filter,mem_bag,List.length_reverse] at hw ⊢
    rw [← up_reverse,flip_twice,List.reverse_reverse,standard.rise_flip]
    exact ⟨hw.1,hw.2.1,by linarith [hw.2.2]⟩
  · intros; simp
  · intros; simp
  · exact fun w _ => (weight_reverse q w).symm

/-- Cut at the unique maximum of a finite walk. Both inequalities are strict. -/
theorem peak_split (q u : ℝ) (n : ℕ) :
    avoid q u n = ∑ j ∈ range (n+1), upto q u j * decline q (n-j) := by
  have h : avoid q u n = law q n (standard.flip.Stays u) := by
    rw [law_prob,avoid]
    simp only [below_iff]
  rw [h,law,sum_filter,at_minimum standard.flip,sum_filter,pairs_sum,
    ← sum_range_reflect (fun j => upto q u j * decline q (n-j)) (n+1)]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self hi',upto_flip,decline,law,law,sum_filter,sum_filter,
    mul_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases hx : standard.flip.Down a ∧ standard.flip.Up b
  · have hs : standard.flip.Split (a++b) a b := ⟨rfl,hx⟩
    simp [hx.1,hx.2,hs.stays,weight_append,ite_mul]
  simp [hx,ite_mul,mul_ite]
  tauto

def positiveMass (q : ℝ) (n : ℕ) := law q n standard.Up

lemma positiveMass_nonneg (hq : Bias q) (n : ℕ) : 0 ≤ positiveMass q n :=
  law_nonneg hq _ _

lemma upto_nonneg (hq : Bias q) (u : ℝ) (n : ℕ) : 0 ≤ upto q u n :=
  law_nonneg hq _ _

lemma upto_le (hq : Bias q) (u : ℝ) (n : ℕ) : upto q u n ≤ positiveMass q n := by
  rw [upto,positiveMass,law_prob,law_prob]
  exact prob_mono hq fun _ h => h.1

lemma peak_total (q : ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), positiveMass q j * decline q (n-j) = 1 := by
  have h : avoid q ((n:ℝ)+1) n = 1 := by
    refine (prob_congr q ?_).trans (prob_true (n := n) _)
    intro w
    refine iff_true_intro ?_
    intro i hi
    have hw : (ones w i:ℝ) ≤ n := by exact_mod_cast (ones_le w hi).trans hi
    simp only [height,one_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) slope_bias.1.le]
  rw [peak_split] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro j hj
  have he : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hv : upto q ((n:ℝ)+1) j = positiveMass q j := by
    rw [upto,positiveMass,law_prob,law_prob]
    apply prob_congr
    intro w
    suffices standard.rise (List.ofFn w) < (n:ℝ)+1 from and_iff_left this
    rw [rise_ofFn,height]
    have hw : (ones w j:ℝ) ≤ n := by exact_mod_cast (ones_le w le_rfl).trans he
    simp only [standard,one_mul]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) slope_bias.1.le]
  rw [hv]

lemma positiveMass_sum (hq : Bias q) (hl : q < slope) : Summable (positiveMass q) := by
  have hp := noRise_pos hq hl
  refine summable_of_sum_range_le (c := 1 / noRise q) (positiveMass_nonneg hq) (fun n => ?_)
  rw [le_div_iff₀ hp,sum_mul]
  apply le_trans _ (peak_total q n).le
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (decline_bounds hq (n-i)).1 (positiveMass_nonneg hq i))).trans ?_
  rw [sum_range_succ]
  exact le_add_of_nonneg_right (mul_nonneg (positiveMass_nonneg hq _)
    (hp.le.trans (decline_bounds hq _).1))

lemma upto_sum (hq : Bias q) (hl : q < slope) (u : ℝ) : Summable (upto q u) :=
  (positiveMass_sum hq hl).of_nonneg_of_le (upto_nonneg hq u) (upto_le hq u)

lemma peak_limit (hq : Bias q) (hl : q < slope)
    {g : ℕ → ℝ} (hs : Summable g) (hp : ∀ i, 0 ≤ g i) :
    Tendsto (fun n => ∑ j ∈ range (n+1), g j * decline q (n-j)) atTop
      (𝓝 (noRise q * ∑' j, g j)) := by
  let f := fun n j : ℕ => if j ≤ n then g j * decline q (n-j) else 0
  have he (n : ℕ) : ∑' j, f n j = ∑ j ∈ range (n+1), g j * decline q (n-j) := by
    rw [tsum_eq_sum (s := range (n+1)) (fun j hj => ite_eq_right (by simpa using hj))]
    exact sum_congr rfl fun i hi => ite_eq_left (by simpa using hi)
  rw [← tsum_mul_left]
  refine Tendsto.congr he (tendsto_tsum_of_dominated_convergence (f := f) hs ?_ ?_)
  · intro j
    apply (((decline_limit hq).comp (tendsto_sub_atTop_nat j)).mul_const (g j)).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [f,hn,mul_comm]
  apply Eventually.of_forall
  intro n j
  rw [Real.norm_eq_abs]
  by_cases hj : j ≤ n
  · rw [show f n j = _ from ite_eq_left hj,abs_of_nonneg (mul_nonneg (hp j)
      ((noRise_pos hq hl).le.trans (decline_bounds hq _).1))]
    exact mul_le_of_le_one_right (hp j) (decline_bounds hq _).2
  simpa [f,hj] using hp j

theorem psi_series (hq : Bias q) (hl : q < slope) (u : ℝ) :
    psi q u = noRise q * ∑' j, upto q u j := by
  apply tendsto_nhds_unique (psi_limit hq u)
  exact (peak_limit hq hl (upto_sum hq hl u) (upto_nonneg hq u)).congr
    (fun n => (peak_split q u n).symm)

theorem maximum_total (hq : Bias q) (hl : q < slope) :
    noRise q * ∑' j, positiveMass q j = 1 :=
  tendsto_nhds_unique (peak_limit hq hl (positiveMass_sum hq hl) (positiveMass_nonneg hq))
    (tendsto_const_nhds.congr (fun n => (peak_total q n).symm))

end

end Collatz.Oscillation
