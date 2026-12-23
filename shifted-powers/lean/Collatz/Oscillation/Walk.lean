module

public import Collatz.Oscillation.Peak
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {q z u : ℝ} {d : ℕ}

open ProbabilityTheory

abbrev Stream := ℕ → Bool

def bitLaw (hq : Bias q) :=
  bernoulliMeasure true false ⟨q,hq.1.le,hq.2.le⟩

instance bitLaw_prob (hq : Bias q) : IsProbabilityMeasure (bitLaw hq) := by
  unfold bitLaw
  infer_instance

def iid (hq : Bias q) : Measure Stream := Measure.infinitePi (fun _ => bitLaw hq)

instance iid_prob (hq : Bias q) : IsProbabilityMeasure (iid hq) := by
  unfold iid
  infer_instance

lemma coin_single (hq : Bias q) (b : Bool) :
    bitLaw hq {b} = ENNReal.ofReal (if b then q else 1-q) := by
  unfold bitLaw
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
  exact ENNReal.ofReal_coe_nnreal.symm

def read (n : ℕ) (ω : Stream) : Bits n := fun i => ω i

def extend (w : Bits n) (i : ℕ) : Bool := if hi : i < n then w ⟨i,hi⟩ else false

lemma read_meas (n : ℕ) : Measurable (read n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

lemma cylinder_eq (w : Bits n) :
    {ω | read n ω = w} = Set.pi (↑(range n) : Set ℕ) (fun i => {extend w i}) := by
  ext ω
  simp only [Set.mem_pi,mem_coe,mem_range,Set.mem_ofPred_eq,Set.mem_singleton_iff]
  constructor
  · intro h i hi
    simpa [read,extend,hi] using congrFun h ⟨i,hi⟩
  intro h
  funext i
  simpa [read,extend] using h i i.isLt

lemma product_wt (q : ℝ) (w : Bits n) :
    ∏ i : Fin n, (if w i then q else 1-q) = wt q w := by
  induction n with
  | zero => simp [wt,count]
  | succ n ih =>
    apply start_cases (P := fun v => ∏ i : Fin (n+1), (if v i then q else 1-q) = wt q v) _ w
    intro b v
    rw [wt_step,Fin.prod_univ_succ]
    simp only [startBit,Fin.cons_zero,Fin.cons_succ,ih]

theorem cylinder_mass (hq : Bias q) (w : Bits n) :
    iid hq {ω | read n ω = w} = ENNReal.ofReal (wt q w) := by
  rw [cylinder_eq,iid,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ← Fin.prod_univ_eq_prod_range,← product_wt,ENNReal.ofReal_prod_of_nonneg]
  · apply prod_congr rfl
    intro i _
    simp [coin_single,extend]
  intro i _
  split
  · exact hq.1.le
  exact hq.compl.1.le

theorem prefix_law (hq : Bias q) (P : Bits n → Prop) :
    iid hq {ω | P (read n ω)} = ENNReal.ofReal (prob q P) := by
  let S := univ.filter P
  let C := fun w : Bits n => {ω | read n ω = w}
  have he : {ω | P (read n ω)} = ⋃ w ∈ S, C w := by
    ext ω
    simp [S,C]
  have hd : (S : Set (Bits n)).PairwiseDisjoint C := by
    intro w _ v _ hne
    exact Set.disjoint_left.mpr fun ω hw hv => hne
      ((show read n ω = w from hw).symm.trans (show read n ω = v from hv))
  have hm (w : Bits n) (_ : w ∈ S) : MeasurableSet (C w) :=
    (read_meas n) (measurableSet_singleton w)
  rw [he,measure_biUnion_finset hd hm,prob_sum,← sum_filter,ENNReal.ofReal_sum_of_nonneg
    (fun w _ => (wt_pos hq w).le)]
  exact sum_congr rfl fun w _ => cylinder_mass hq w

def walk (ω : Stream) (i : ℕ) := height slope 1 (read i ω) i

lemma walk_meas (n : ℕ) : Measurable (fun ω => walk ω n) :=
  (measurable_of_finite (fun w : Bits n => height slope 1 w n)).comp (read_meas n)

lemma walk_zero (ω : Stream) : walk ω 0 = 0 := by simp [walk]

lemma walk_prefix (ω : Stream) (h : m ≤ n) :
    walk ω m = height slope 1 (read n ω) m := by
  suffices he : ones (read m ω) m = ones (read n ω) m by simp [walk,height,he]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp [hi',hi'.trans_le h,read]

theorem walk_injective (ω : Stream) : Function.Injective (walk ω) := by
  suffices h : ∀ i j : ℕ, i < j → walk ω i ≠ walk ω j by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h' => h _ _ h' he.symm)
      (le_of_not_gt fun h' => h _ _ h' he)
  intro i j hij he
  let f := fun i => ones (read i ω) i
  have hw (k : ℕ) : walk ω k = (f k:ℝ) - k * Rates.slope := by
    simp [walk,height,f]
  rw [hw,hw] at he
  have hh : (f i:ℝ) < f j := by
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr hij) slope_bias.1]
  apply slope_free (f j - f i) (j-i) (by omega)
  rw [Nat.cast_sub (Nat.cast_le.mp hh.le),Nat.cast_sub hij.le]
  linarith

def staysBelow (u : ℝ) (n : ℕ) : Set Stream :=
  {ω | ∀ i ≤ n, walk ω i < u}

lemma staysBelow_meas (u : ℝ) (n : ℕ) : MeasurableSet (staysBelow u n) := by
  simp only [staysBelow,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt (walk_meas i) measurable_const

theorem below_law (hq : Bias q) (u : ℝ) (n : ℕ) :
    iid hq (staysBelow u n) = ENNReal.ofReal (avoid q u n) := by
  rw [avoid,← prefix_law hq]
  congr 1
  ext ω
  exact ⟨fun h i hi => (walk_prefix ω hi) ▸ h i hi,
    fun h i hi => (walk_prefix ω hi).symm ▸ h i hi⟩

end

end Collatz.Oscillation
