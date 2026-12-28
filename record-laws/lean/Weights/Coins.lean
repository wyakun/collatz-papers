module

public import Weights.Slices
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli

/-! Independent shortcut bits. Finite Bernoulli sums agree exactly with cylinder probabilities. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates MeasureTheory
open scoped ENNReal NNReal
abbrev Ω := ℕ → Bool

variable {n m i : ℕ} {q : ℝ}

def takeBits (n : ℕ) (z : Ω) : Bits n := fun i => z i
def shift (d : ℕ) (z : Ω) : Ω := fun i => z (d+i)
def extend (w : Bits n) : Ω := fun i => if h : i < n then w ⟨i,h⟩ else false
def cyl (w : Bits n) : Set Ω := {z | takeBits n z = w}
def watch (A : Bits n → Prop) : Set Ω := {z | A (takeBits n z)}

lemma extend_take (w : Bits n) : takeBits n (extend w) = w := by
  ext i
  simp [takeBits,extend]

lemma take_add (m n : ℕ) (z : Ω) :
    takeBits (m+n) z = Fin.append (takeBits m z) (takeBits n (shift m z)) := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j; rw [Fin.append_left]; rfl
  · intro j; rw [Fin.append_right]; rfl

lemma front_take (hm : m ≤ n) (z : Ω) : front m (takeBits n z) = takeBits m z := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [take_add,front_append]

lemma cyl_le {w : Bits n} {z : Ω} (h : z ∈ cyl w) (hi : i ≤ n) :
    takeBits i z = front i w := by rw [← front_take hi z,show takeBits n z = w from h]

lemma cyl_pi (w : Bits n) :
    cyl w = Set.pi (↑(range n) : Set ℕ) (fun i => {extend w i}) := by
  ext z
  rw [Set.mem_pi]
  change takeBits n z = w ↔ _
  constructor
  · intro h i hi
    have hl : i < n := mem_range.mp hi
    change z i = _
    rw [extend,dite_eq_left hl]
    exact congrFun h ⟨i,hl⟩
  intro h
  ext i
  have he : z i = extend w i := h i (mem_range.mpr i.isLt)
  simpa only [takeBits,extend,dite_eq_left i.isLt] using he

lemma cyl_meas (w : Bits n) : MeasurableSet (cyl w) := by
  rw [cyl_pi]
  exact (measurableSet_pi (range n).countable_toSet).mpr (.inl fun _ _ => measurableSet_singleton _)

lemma watch_eq (A : Bits n → Prop) :
    watch A = ⋃ w ∈ univ.filter A, cyl w := by
  ext z
  simp [watch,cyl]

lemma watch_meas (A : Bits n → Prop) : MeasurableSet (watch A) := by
  rw [watch_eq]
  exact MeasurableSet.biUnion (univ.filter A).countable_toSet fun w _ => cyl_meas w

def coin (hq : Bias q) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨q,hq.1.le,hq.2.le⟩

instance coin_prob (hq : Bias q) : IsProbabilityMeasure (coin hq) := by
  unfold coin
  infer_instance

def coins (hq : Bias q) : Measure Ω := Measure.infinitePi (fun _ : ℕ => coin hq)
instance coins_prob (hq : Bias q) : IsProbabilityMeasure (coins hq) := by
  unfold coins
  infer_instance

def bitWt (q : ℝ) (b : Bool) := if b then q else 1-q

lemma coin_mass (hq : Bias q) (b : Bool) : (coin hq).real {b} = bitWt q b := by
  rw [coin,ProbabilityTheory.bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  cases b <;> simp [bitWt]

lemma product_bits (q : ℝ) (z : Ω) (n : ℕ) :
    ∏ i ∈ range n, bitWt q (z i) = wt q (takeBits n z) := by
  induction n with
  | zero => simp [wt,count]
  | succ n ih =>
    rw [prod_range_succ,ih,take_add n 1 z,wt_append]
    have he : takeBits 1 (shift n z) = single (z n) := by
      ext i; fin_cases i; rfl
    rw [he]
    cases h : z n <;> simp [bitWt,wt,count,ones_succ,single]

lemma cyl_mass (hq : Bias q) (w : Bits n) : (coins hq).real (cyl w) = wt q w := by
  rw [measureReal_def,coins,cyl_pi,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  simp only [← measureReal_def,coin_mass,product_bits,extend_take]

lemma watch_mass (hq : Bias q) (A : Bits n → Prop) :
    (coins hq).real (watch A) = prob q A := by
  have hd : (↑(univ.filter A) : Set (Bits n)).PairwiseDisjoint cyl := by
    intro u _ w _ h
    exact Set.disjoint_left.mpr fun z hu hw => h ((show takeBits _ z = u from hu).symm.trans hw)
  rw [watch_eq,measureReal_biUnion_finset hd (fun w _ => cyl_meas w),prob_sum,← sum_filter]
  exact sum_congr rfl fun _ _ => cyl_mass _ _

end
end Collatz.Weights
