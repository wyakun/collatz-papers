module

public import Energy.Projection.Numeric

@[expose] public section

/-! Averaging along the doubling orbit makes a finite row constant on the units. -/

namespace Energy.Entropy
open Real Finset Filter Topology
noncomputable section

lemma hop (k : ℕ) : ∃ a : ℕ, 2^cycleLength k = 1+3^(k+1)*(1+3*a) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨a+3^k*(1+3*a)^2+(3^k)^2*(1+3*a)^3,?_⟩
    rw [show cycleLength (k+1) = cycleLength k*3 by unfold cycleLength;ring,
      pow_mul,ha]
    ring

variable {f : Row}

lemma double_repeat (h : ∀ v, f (2*v) = f v) (k v : ℕ) : f (2^k*v) = f v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_assoc,h,ih]

lemma triple_shift {k : ℕ} (hl : Level (k+2) f) (h : ∀ v, f (2*v) = f v) (v : ℕ) :
    f (v + 3^(k+1)*(v%3)) = f v := by
  obtain ⟨a,ha⟩ := hop k
  apply Eq.trans _ (double_repeat h (cycleLength k) v)
  apply congr_periodic hl
  rw [ha,show (1+3^(k+1)*(1+3*a))*v =
      v+3^(k+1)*(v%3)+3^(k+2)*(v/3+a*v) by
    have hv := Nat.mod_add_div v 3
    calc
      _ = v+3^(k+1)*(v%3+3*(v/3))+3^(k+2)*(a*v) := by rw [hv];ring
      _ = _ := by ring]
  simp [Nat.ModEq]

lemma lower_period {k : ℕ} (hl : Level (k+2) f) (h : ∀ v, f (2*v) = f v)
    (h0 : ∀ v, v%3 = 0 → f v = 0) : Level (k+1) f := by
  intro v
  have he : (v+3^(k+1))%3 = v%3 := by rw [pow_succ];omega
  have hv := triple_shift hl h v
  have hw := triple_shift hl h (v+3^(k+1))
  rw [he] at hw
  rcases (show v%3 = 0 ∨ v%3 = 1 ∨ v%3 = 2 by omega) with hz|hz|hz
  · rw [h0 v hz,h0 _ (he.trans hz)]
  · simpa only [hz,mul_one] using hv
  rw [hz,show v+3^(k+1)+3^(k+1)*2 = v+3^(k+2) by ring,hl v] at hw
  exact hw.symm

lemma unit_const {k : ℕ} (hl : Level (k+1) f) (h : ∀ v, f (2*v) = f v)
    (h0 : ∀ v, v%3 = 0 → f v = 0) {v : ℕ} (hv : v%3 ≠ 0) : f v = f 1 := by
  induction k with
  | zero =>
    rw [← hl.map_mod_nat v,show 3^(0+1)=3 by rfl]
    rcases (show v%3 = 1 ∨ v%3 = 2 by omega) with hs|hs
    · rw [hs]
    rw [hs];exact h 1
  | succ k ih => exact ih (lower_period hl h h0)

lemma units_double {v : ℕ} (h : v%3 = 0) (i : ℕ) : (2^i*v)%3 = 0 := by
  rw [Nat.mul_mod,h,mul_zero,Nat.zero_mod]

lemma mean_power {n : ℕ} (hf : Level n f) (i : ℕ) :
    rowMean n (fun v => f (2^i*v)) = rowMean n f := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [pow_succ,mul_assoc]
    exact (mean_double (periodic_mul hf (2^i))).trans ih

def orbitSum (k : ℕ) (f : Row) (v : ℕ) := ∑ i ∈ range (cycleLength k), f (2^i*v)

lemma cover {k : ℕ} (hl : Level (k+1) f) (hn : ∀ v, 0 ≤ f v)
    (h0 : ∀ v, v%3 = 0 → f v = 0) (hm : rowMean (k+1) f = 1)
    {v : ℕ} (hv : v%3 ≠ 0) : (cycleLength k:ℝ) ≤ orbitSum k f v := by
  have hs : Level (k+1) (orbitSum k f) := by
    intro w
    apply sum_congr rfl
    intro i _
    exact periodic_mul hl (2^i) w
  have hz (w : ℕ) (hw : w%3 = 0) : orbitSum k f w = 0 :=
    sum_eq_zero fun i _ => h0 _ (units_double hw i)
  have hd (w : ℕ) : orbitSum k f (2*w) = orbitSum k f w := by
    have h := sum_range_succ' (fun i => f (2^i*w)) (cycleLength k)
    rw [sum_range_succ,congr_periodic hl (cycle_close k w)] at h
    simp only [pow_zero,one_mul,pow_succ,mul_assoc] at h
    exact (add_right_cancel h).symm
  have hu : rowMean (k+1) (orbitSum k f) = cycleLength k := by
    unfold orbitSum
    rw [mean_of_sum (k+1) (cycleLength k) (fun i v => f (2^i*v))]
    simp [mean_power hl,hm]
  rw [← hu]
  apply (mean_le _ (g := fun _ => orbitSum k f v) _).trans_eq (mean_const _ _)
  intro w
  by_cases hw : w%3 = 0
  · rw [hz w hw]; exact sum_nonneg fun i _ => hn _
  rw [unit_const hs hd hz hw,unit_const hs hd hz hv]

lemma cover_mean {k n : ℕ} {g : Row} {ε : ℝ} (hl : Level (k+1) f) (hn : ∀ v, 0 ≤ f v)
    (h0 : ∀ v, v%3 = 0 → f v = 0) (hm : rowMean (k+1) f = 1)
    (hg : ∀ v, 0 ≤ g v) (hz : ∀ v, v%3 = 0 → g v = 0)
    (h : ∀ i < cycleLength k, rowMean n (fun v => g v * f (2^i*v)) ≤ ε) :
    rowMean n g ≤ ε := by
  have hc : (0:ℝ) < cycleLength k := by exact_mod_cast length_pos k
  apply le_of_mul_le_mul_left _ hc
  rw [← mean_mul]
  apply le_trans (b := rowMean n (fun v => ∑ i ∈ range (cycleLength k), g v*f (2^i*v)))
  · apply mean_le
    intro v
    rw [← mul_sum,mul_comm]
    by_cases hv : v%3 = 0
    · rw [hz v hv,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (cover hl hn h0 hm hv) (hg v)
  rw [mean_of_sum n (cycleLength k) (fun i v => g v*f (2^i*v))]
  exact (sum_le_sum (fun i hi => h i (mem_range.mp hi))).trans_eq (by simp)

end
end Energy.Entropy
