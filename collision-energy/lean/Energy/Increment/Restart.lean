module

public import Energy.Increment.Rows

@[expose] public section

/-! Restart the tail recursion at level k. The two translates keep
the convention at an atom, including an atom at the comparison point. -/

namespace Energy.Increment.Grid
open Height Edge Gaussian Real Finset
noncomputable section

variable {p : ℕ → Row}

def mixed (p : ℕ → Row) (k n : ℕ) (x : ℝ) :=
  integrate p k (fun v => kernel n (x-log (rho k v)))

lemma mixed_interval (hp : Family p) (k n : ℕ) (x : ℝ) :
    0 ≤ mixed p k n x ∧ mixed p k n x ≤ 1 :=
  interval hp _ fun _ => kernel_bounds _ _

lemma mixed_zero (p : ℕ → Row) (k : ℕ) (x : ℝ) : mixed p k 0 x = height p k x := by
  unfold mixed height observe
  congr 1
  funext v
  simp only [kernel_zero,flag,sub_lt_zero]

lemma mixed_exact (hp : Family p) (k n : ℕ) (x : ℝ) : Edge.op (mixed p k) n x = 0 := by
  rw [Edge.op,mixed,mixed,mixed,← mul,← mul,← sub,← sub,← const hp k 0]
  congr 1
  funext v
  rw [show x+a-log (rho k v) = x-log (rho k v)+a by ring,
    show x-b-log (rho k v) = x-log (rho k v)-b by ring]
  exact kernel_rec _ _

def slopeCut (T x y : ℝ) := min 1 (max (T*(y-x)) 0)

lemma slopeCut_interval (T x y : ℝ) : 0 ≤ slopeCut T x y ∧ slopeCut T x y ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩

lemma slopeCut_between {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    flag (x+1/T) y ≤ slopeCut T x y ∧ slopeCut T x y ≤ flag x y := by
  constructor
  · rw [flag]
    split
    next h =>
      have hu := (div_le_iff₀ hT).mp (show 1/T ≤ y-x by linarith)
      exact le_min le_rfl ((by rwa [mul_comm] : 1 ≤ T*(y-x)).trans (le_max_left _ _))
    exact (slopeCut_interval _ _ _).1
  rw [flag]
  split
  · exact (slopeCut_interval _ _ _).2
  next h =>
    exact min_le_of_right_le (max_le (mul_nonpos_of_nonneg_of_nonpos hT.le
      (sub_nonpos.mpr (le_of_not_gt h))) le_rfl)

lemma slopeCut_control {T : ℝ} (hT : 1 ≤ T) (m : ℕ) (x : ℝ) :
    Control (slopeCut T x) m T := by
  have ht := zero_le_one.trans hT
  refine ⟨ht,fun y _ => ?_,fun y z _ _ => ?_⟩
  · rw [abs_of_nonneg (slopeCut_interval _ _ _).1]
    exact (slopeCut_interval _ _ _).2.trans hT
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_
    ((abs_max_sub_max_le_abs _ _ _).trans ?_))
  · rw [sub_self,abs_zero]
    exact mul_nonneg ht (abs_nonneg _)
  rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_nonneg ht]

def smear (p : ℕ → Row) (k : ℕ) (T : ℝ) (n : ℕ) (x : ℝ) :=
  observe p (n+k) (slopeCut T x)

lemma smear_bounds (hp : Family p) (k : ℕ) {T : ℝ} (hT : 0 < T) (n : ℕ) (x : ℝ) :
    height p (n+k) (x+1/T) ≤ smear p k T n x ∧ smear p k T n x ≤ height p (n+k) x :=
  ⟨mono hp (fun _ => (slopeCut_between hT _ _).1),
    mono hp (fun _ => (slopeCut_between hT _ _).2)⟩

lemma smear_step (hm : Mixing) (hP : PairMoment) {K : ℝ} (hK : Uniform K)
    (hp : Family p) (k : ℕ) {T : ℝ} (hT : 1 ≤ T) (n : ℕ) (x : ℝ) :
    |Edge.op (smear p k T) n x| ≤ T * |budget K (k+n)| := by
  have hl : leftShift (slopeCut T x) = slopeCut T (x+a) := by
    funext y
    rw [leftShift,slopeCut,slopeCut,show y-a-x = y-(x+a) by ring]
  have hr : rightShift (slopeCut T x) = slopeCut T (x-b) := by
    funext y
    rw [rightShift,slopeCut,slopeCut,show y+b-x = y-(x-b) by ring]
  have h := step_all hm hP hK hp (slopeCut_control hT (n+k) x)
  rw [hl,hr] at h
  unfold Edge.op smear
  rw [Nat.succ_add,Nat.add_comm k n]
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (zero_le_one.trans hT))

lemma accumulate {T : ℝ} (hT : 0 ≤ T) {e : ℕ → ℝ} (he : Rapid e) (k : ℕ)
    {f g : ℕ → ℝ → ℝ} (hf : ∀ n x, f n x ≤ 1) (hg : ∀ n x, 0 ≤ g n x)
    (hi : ∀ x, f 0 x ≤ g 0 x)
    (hop : ∀ n x, Edge.op f n x - Edge.op g n x ≤ T * |e (k+n)|) (n : ℕ) (x : ℝ) :
    f n x ≤ g n x + T * tail e k := by
  let L (j : ℕ) := T * ∑ i ∈ range j, |e (k+i)|
  have hl (j : ℕ) : 0 ≤ L j := mul_nonneg hT (sum_nonneg fun _ _ => abs_nonneg _)
  have h0 : L 0 = 0 := by simp [L]
  have hstep (j : ℕ) : L (j+1) = L j + T * |e (k+j)| := by
    simp only [L,sum_range_succ,mul_add]
  have h : f n x - g n x - L n ≤ 0 := by
    refine full_comparison (f := fun i y => f i y - g i y - L i) (fun i y => ?_)
      (fun y => ?_) (fun i y => ?_) n x
    · linarith [hf i y,hg i y,hl i]
    · linarith [hi y]
    have hh := hop i y
    rw [Edge.op,Edge.op] at hh
    rw [Edge.op]
    linarith [hstep i,mul_nonneg hT (abs_nonneg (e (k+i)))]
  have hb : L n ≤ T * tail e k := mul_le_mul_of_nonneg_left (he.sum_block k n) hT
  linarith

def Bracket (s E : ℝ) (f g : ℝ → ℝ) :=
  ∀ x, f (x+s) ≤ g x + E ∧ g (x+s) ≤ f x + E

lemma restart (hm : Mixing) (hP : PairMoment) {K : ℝ} (hK : Uniform K)
    (hp : Family p) (k n : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    Bracket (1/T) (T * tail (budget K) k) (height p (n+k)) (mixed p k n) := by
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hr := budget_rapid hm hP K
  have hs := smear_bounds hp k ht
  have hu := smear_step hm hP hK hp k hT
  have hb (x : ℝ) : height p k (x+1/T) ≤ smear p k T 0 x ∧
      smear p k T 0 x ≤ height p k x := by simpa using hs 0 x
  intro x
  constructor
  · apply (hs n x).1.trans
    refine accumulate ht.le hr k (f := smear p k T) (g := mixed p k)
      (fun i y => (hs i y).2.trans (height_interval hp _ _).2)
      (fun i y => (mixed_interval hp k i y).1) (fun y => ?_) (fun i y => ?_) n x
    · rw [mixed_zero]; exact (hb y).2
    rw [mixed_exact hp,sub_zero]
    exact (abs_le.mp (hu i y)).2
  apply le_trans _ (add_le_add_left (hs n x).2 _)
  refine accumulate ht.le hr k (f := fun i y => mixed p k i (y+1/T)) (g := smear p k T)
    (fun i y => (mixed_interval hp k i _).2)
    (fun i y => (height_interval hp _ _).1.trans (hs i y).1)
    (fun y => ?_) (fun i y => ?_) n x
  · rw [mixed_zero]; exact (hb y).1
  have he : Edge.op (fun j z => mixed p k j (z+1/T)) i y = 0 := by
    rw [Edge.op,show y+a+1/T=y+1/T+a by ring,show y-b+1/T=y+1/T-b by ring]
    exact mixed_exact hp k i _
  rw [he]
  linarith [(abs_le.mp (hu i y)).1]

end
end Energy.Increment.Grid
