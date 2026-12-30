module

public import Energy.Rapid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Sums on a translate of the integer lattice. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

def GridSum (x : ℝ) (f : ℝ → ℝ) : Prop := Summable fun k : ℤ => f (x+k)

def grid (x : ℝ) (f : ℝ → ℝ) := ∑' k : ℤ, f (x+k)

variable {x y : ℝ} {f g : ℝ → ℝ}

lemma grid_mono (hf : GridSum x f) (hg : GridSum x g) (h : ∀ v, f v ≤ g v) :
    grid x f ≤ grid x g :=
  Summable.tsum_le_tsum (fun _ => h _) hf hg

lemma grid_nn (x : ℝ) (h : ∀ v, 0 ≤ f v) : 0 ≤ grid x f :=
  tsum_nonneg (fun _ => h _)

lemma GridSum.add (hf : GridSum x f) (hg : GridSum x g) :
    GridSum x (fun v => f v + g v) := Summable.add hf hg

lemma GridSum.sub (hf : GridSum x f) (hg : GridSum x g) :
    GridSum x (fun v => f v - g v) := Summable.sub hf hg

lemma GridSum.mul (hf : GridSum x f) (a : ℝ) :
    GridSum x (fun v => a * f v) := Summable.mul_left a hf

lemma grid_add (hf : GridSum x f) (hg : GridSum x g) :
    grid x (fun v => f v + g v) = grid x f + grid x g := Summable.tsum_add hf hg

lemma grid_sub (hf : GridSum x f) (hg : GridSum x g) :
    grid x (fun v => f v - g v) = grid x f - grid x g := Summable.tsum_sub hf hg

lemma grid_mul (x a : ℝ) (f : ℝ → ℝ) :
    grid x (fun v => a * f v) = a * grid x f := tsum_mul_left

lemma GridSum.shift (hf : GridSum (x+y) f) : GridSum x (fun v => f (v+y)) := by
  unfold GridSum at *
  simpa only [add_right_comm x y] using hf

lemma grid_shift (x y : ℝ) (f : ℝ → ℝ) :
    grid x (fun v => f (v+y)) = grid (x+y) f := by
  unfold grid
  simp only [add_right_comm x y]

lemma grid_int (x : ℝ) (i : ℤ) (f : ℝ → ℝ) :
    grid (x+i) f = grid x f := by
  unfold grid
  simp only [add_assoc,← Int.cast_add]
  exact (Equiv.addLeft i).tsum_eq (fun k : ℤ => f (x+k))

lemma grid_back (x : ℝ) (f : ℝ → ℝ) :
    grid x (fun v => f (v-1)) = grid x f := by
  simpa only [Int.cast_neg,Int.cast_one,sub_eq_add_neg,← grid_shift] using grid_int x (-1) f

lemma GridSum.back (hf : GridSum x f) : GridSum x (fun v => f (v-1)) := by
  have hh := (Equiv.addRight (-1:ℤ)).summable_iff.mpr
    (show Summable (fun k : ℤ => f (x+k)) from hf)
  simpa only [GridSum,Function.comp_def,Equiv.coe_addRight,Int.cast_add,Int.cast_neg,
    Int.cast_one,← add_assoc,sub_eq_add_neg] using hh

lemma grid_parts (hf : GridSum x f) :
    grid x f = ∑' n : ℕ, (f (x+n) + f (x-1-n)) := by
  have h := tsum_nat_add_neg_add_one (show Summable (fun k : ℤ => f (x+k)) from hf)
  rw [grid,← h]
  apply tsum_congr
  intro n
  push_cast
  ring_nf

lemma grid_rebase (x z : ℝ) (f : ℝ → ℝ) :
    ∃ y, z ≤ y ∧ y < z+1 ∧ grid x f = grid y f := by
  let i := ⌊x-z⌋
  refine ⟨x-i,?_,?_,?_⟩
  · linarith [show (i:ℝ) ≤ x-z from Int.floor_le _]
  · linarith [show x-z < i+1 from Int.lt_floor_add_one _]
  simpa only [Int.cast_neg,sub_eq_add_neg] using (grid_int x (-i) f).symm

def geom (r : ℝ) := (1-exp (-r))⁻¹

lemma decay_lt {r : ℝ} (hr : 0 < r) : exp (-r) < 1 := exp_lt_one_iff.mpr (by linarith)

lemma geom_pos {r : ℝ} (hr : 0 < r) : 0 < geom r :=
  inv_pos.mpr (sub_pos.mpr (decay_lt hr))

lemma geo_sum {r : ℝ} (hr : 0 < r) : HasSum (fun n : ℕ => exp (-r)^n) (geom r) :=
  hasSum_geometric_of_lt_one (exp_pos _).le (decay_lt hr)

lemma geo_linear {r : ℝ} (hr : 0 < r) :
    Summable fun n : ℕ => (n:ℝ)*exp (-r)^n := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖exp (-r)‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact decay_lt hr)
  simpa using h

end
end Energy.Front

/-! Geometric tails and bounds on a bounded segment of any translated lattice. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

variable {f : ℝ → ℝ} {r u z A B : ℝ}

lemma gridSum_int (x : ℝ) (i : ℤ) (f : ℝ → ℝ) :
    GridSum (x+i) f ↔ GridSum x f := by
  unfold GridSum
  simp only [add_assoc,← Int.cast_add]
  exact (Equiv.addLeft i).summable_iff (f := fun k : ℤ => f (x+k))

lemma grid_geom (hn : ∀ v, 0 ≤ f v) (hr : 0 < r) (hu : 0 < u) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hi : ∀ v, z ≤ v → f v ≤ A * exp (-r*(v-z)))
    (lo : ∀ v, v < z → f v ≤ B * exp (-u*(z-v))) (x : ℝ) :
    GridSum x f ∧ grid x f ≤ A * geom r + B * geom u := by
  let i := ⌊x-z⌋
  let y := x + ((-i:ℤ):ℝ)
  have hy : z ≤ y := by
    unfold y
    rw [Int.cast_neg]
    linarith [show (i:ℝ) ≤ x-z from Int.floor_le _]
  have hz : y < z+1 := by
    unfold y
    rw [Int.cast_neg]
    linarith [show x-z < i+1 from Int.lt_floor_add_one _]
  have h (n : ℕ) : f (y+(n:ℝ)) ≤ A * exp (-r)^n := by
    refine (hi _ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans ?_
    rw [← exp_nat_mul]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA
    nlinarith
  have h' (n : ℕ) : f (y-1-(n:ℝ)) ≤ B * exp (-u)^n := by
    refine (lo _ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans ?_
    rw [← exp_nat_mul]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB
    nlinarith
  have s := (geo_sum hr).mul_left A
  have t := (geo_sum hu).mul_left B
  have hs : Summable (fun n : ℕ => f (y+n)) :=
    .of_nonneg_of_le (fun _ => hn _) h s.summable
  have ht : Summable (fun n : ℕ => f (y-1-n)) :=
    .of_nonneg_of_le (fun _ => hn _) h' t.summable
  have hg : GridSum y f := by
    unfold GridSum
    apply Summable.of_nat_of_neg_add_one
    · simpa using hs
    simpa only [Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,
      neg_add_rev,← add_assoc,sub_eq_add_neg] using ht
  refine ⟨(gridSum_int x (-i) f).mp hg,?_⟩
  rw [← grid_int x (-i) f,grid_parts hg,hs.tsum_add ht]
  exact add_le_add ((hs.tsum_le_tsum h s.summable).trans_eq s.tsum_eq)
    ((ht.tsum_le_tsum h' t.summable).trans_eq t.tsum_eq)

def rightTail (r z v : ℝ) := if z ≤ v then exp (-r*v) else 0

lemma right_bound (hr : 0 < r) (z x : ℝ) :
    GridSum x (rightTail r z) ∧ grid x (rightTail r z) ≤ exp (-r*z) * geom r := by
  have h := grid_geom (f := rightTail r z) (z := z)
    (fun v => by unfold rightTail; split <;> positivity) hr hr
    (exp_pos (-r*z)).le (le_refl 0)
  have h₁ (v : ℝ) (hv : z ≤ v) : rightTail r z v ≤ exp (-r*z)*exp (-r*(v-z)) := by
    rw [rightTail,ite_eq_left hv,← exp_add,show -r*z+-r*(v-z) = -r*v by ring]
  have h₂ (v : ℝ) (hv : v < z) : rightTail r z v ≤ 0 * exp (-r*(z-v)) := by
    rw [rightTail,ite_eq_right hv.not_ge,zero_mul]
  simpa only [zero_mul,add_zero] using h h₁ h₂ x

def band (z R v : ℝ) : ℝ := if z-R ≤ v ∧ v ≤ z then 1 else 0

lemma band_bound {R : ℝ} (hR : 0 ≤ R) (z x : ℝ) :
    GridSum x (band z R) ∧ grid x (band z R) ≤ R+1 := by
  have hs (y : ℝ) : GridSum y (band z R) := by
    apply (grid_geom (f := band z R) (z := z) (fun v => by unfold band;split <;> norm_num)
      one_pos one_pos (exp_pos R).le (exp_pos R).le ?_ ?_ y).1
    · intro v hv
      unfold band
      split
      · next h' => rw [← exp_add,one_le_exp_iff];linarith [h'.2]
      exact (by positivity)
    intro v hv
    unfold band
    split
    · next h' => rw [← exp_add,one_le_exp_iff];linarith [h'.1]
    exact (by positivity)
  refine ⟨hs x,?_⟩
  obtain ⟨y,hy,hy',he⟩ := grid_rebase x (z-R) (band z R)
  rw [he,grid_parts (hs y)]
  let N := ⌊R⌋₊+1
  rw [tsum_eq_sum (s := range N)]
  · apply (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans
    · simp only [sum_const,card_range,nsmul_eq_mul,mul_one,N,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le hR]
    intro n hn
    have hn' : 0 ≤ (n:ℝ) := by positivity
    have hb : band z R (y-1-n) = 0 := by rw [band,ite_eq_right (by intro hv;linarith [hv.1])]
    rw [hb,add_zero,band]
    split <;> norm_num
  intro n hn
  have hi : ⌊R⌋₊ < n := Nat.lt_of_succ_le (le_of_not_gt (mt mem_range.mpr hn))
  have hj : R < (n:ℝ) := (Nat.lt_floor_add_one R).trans_le
    (by exact_mod_cast Nat.succ_le_of_lt hi)
  rw [band,ite_eq_right (by intro hv;linarith [hv.2]),band,ite_eq_right (by intro hv;linarith [hv.1]),add_zero]

end
end Energy.Front
