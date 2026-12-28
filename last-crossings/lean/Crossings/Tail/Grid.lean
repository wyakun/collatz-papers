module
public import Crossings.Tail.Periodic
public import Crossings.Finite.Minimum
public import Crossings.PrescriptionBridge.Affine

/-! Exact integer levels, their cardinalities and the one-parameter upper estimate. -/
@[expose] public section
noncomputable section
namespace Crossings.Tail
open Crossings.Finite Finset Function Filter
open scoped Classical Topology
open Crossings.PrescriptionBridge (Initial duration_grow)

variable {x : ℕ → ℕ} {l m k : ℕ} {z : ℝ} {C : Format} {β : ℕ → ℝ}

/-- Lower and upper bit heights of the full open band at depth n. -/
def low (x : ℕ → ℕ) (l n : ℕ) : ℝ := bitMin (x n) (duration l n)

def high (x : ℕ → ℕ) (l n : ℕ) : ℝ := bits (step^[duration l n] (x n))

/-- Ordered tuples of all integer levels, without restricting the denominator to distinct ones. -/
def fraction (mode : Mode) (k : ℕ) (C : Format) (x : ℕ → ℕ) (l : ℕ)
    (β : ℕ → ℝ) (n : ℕ) : ℝ :=
  (best 1 (mode.count k C (x n) (duration l n) (low x l n) (high x l n) (β n)) : ℝ) /
    ((levels (low x l n) (high x l n)).card:ℝ)^k

theorem levels_error {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |((levels a b).card:ℝ) - (b-a)| ≤ 1 := by
  rcases hab.eq_or_lt with rfl|lt
  · have e : levels a a = ∅ := by
      ext m
      simp only [mem_levels, notMem_empty, iff_false]
      exact fun h => h.1.not_ge h.2.le
    simp [e]
  · have e := levels_card ha lt
    rw [abs_le]
    constructor <;> linarith

variable (hx : Initial x l m z)
include hx

theorem low_error (n : ℕ) :
    |low x l n - duration l n| ≤ 2*l+2 := by
  have bot := (bitMin_spec (x n) (duration l n)).1
  obtain ⟨i,hi,e⟩ := bot
  dsimp only at e
  have lo := (abs_le.mp (hx.profile n i hi.2)).1
  have hi := (abs_le.mp (hx.profile n 0 (Nat.zero_le _))).2
  rw [Nat.cast_zero,mul_zero,add_zero] at hi
  have u := bitMin_le (x n) (Nat.zero_le (duration l n))
  have p := mul_nonneg hx.rises.le (Nat.cast_nonneg i)
  rw [low,abs_le]
  constructor <;> linarith

theorem grid_error (n : ℕ) {i : ℕ} (hi : i ≤ duration l n) :
    |((levels (low x l n) (bits (step^[i] (x n)))).card:ℝ) - velocity l m * i| ≤
      4*l+5 := by
  have a := abs_le.mp (low_error hx n)
  have b := abs_le.mp (hx.profile n i hi)
  have h : low x l n ≤ bits (step^[i] (x n)) := bitMin_le _ hi
  have c := abs_le.mp (levels_error (bitMin_nonneg _ _) h)
  unfold low at *
  rw [abs_le]
  constructor <;> linarith

theorem full_grid (n : ℕ) :
    |((levels (low x l n) (high x l n)).card:ℝ) - velocity l m * duration l n| ≤
      4*l+5 :=
  grid_error hx n le_rfl

theorem eventually_band : ∀ᶠ n in atTop, Band (x n) (duration l n) (low x l n) (high x l n) := by
  filter_upwards [(duration_large hx.positive).eventually
    (eventually_gt_atTop ((4*l+4:ℝ)/velocity l m))] with n hn
  have p := (div_lt_iff₀ hx.rises).mp hn
  have a := (abs_le.mp (low_error hx n)).2
  have b := (abs_le.mp (hx.profile n _ le_rfl)).1
  refine ⟨le_rfl,?_,le_rfl⟩
  unfold high
  linarith

theorem full_limit :
    Tendsto (fun n => ((levels (low x l n) (high x l n)).card:ℝ)/duration l n) atTop
      (𝓝 (velocity l m)) := by
  have err := (duration_large hx.positive).const_div_atTop (4*l+5)
  have lo := (tendsto_const_nhds (x:=velocity l m)).sub err
  have hi := (tendsto_const_nhds (x:=velocity l m)).add err
  rw [sub_zero] at lo
  rw [add_zero] at hi
  have p (n : ℕ) : 0 < (duration l n:ℝ) := by
    have := hx.positive
    unfold duration
    positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro n
    rw [le_div_iff₀ (p n),sub_mul,div_mul_cancel₀ _ (p n).ne']
    linarith [(abs_le.mp (full_grid hx n)).1]
  · intro n
    rw [div_le_iff₀ (p n),add_mul,div_mul_cancel₀ _ (p n).ne']
    linarith [(abs_le.mp (full_grid hx n)).2]

/-- Integer levels below the beginning of the final repetitions of V.
The bound is uniform in depth, including the endpoint choices of z. -/
theorem tail_grid (n : ℕ) :
    ∃ j ≤ 4^n, Periodic (x n) l m j (4^n) ∧
      |((levels (low x l n) (bits (step^[l*j] (x n)))).card:ℝ) -
        z * velocity l m * duration l n| ≤ 4*l+5+velocity l m*l := by
  obtain ⟨j,hj,a,b,p⟩ := hx.tail n
  have e := abs_le.mp (grid_error hx n (i:=l*j) (Nat.mul_le_mul_left _ hj))
  have lp := mul_nonneg hx.rises.le (Nat.cast_nonneg l)
  have lo := mul_le_mul_of_nonneg_left a hx.rises.le
  have hi := mul_le_mul_of_nonneg_left b hx.rises.le
  refine ⟨j,hj,p,?_⟩
  rw [abs_le]
  constructor <;> linarith

theorem upper_count (mode : Mode) (k : ℕ) (f : FullFormat C) (n : ℕ)
    (band : Band (x n) (duration l n) (low x l n) (high x l n)) (bp : 0 ≤ β n)
    (hr : ∀ r, Offset C (β n*duration l n) (phase l m r)) :
    (best 1 (mode.count k C (x n) (duration l n) (low x l n) (high x l n) (β n)) : ℝ) ≤
      (z * velocity l m * duration l n + (4*l+5+velocity l m*l))^k := by
  obtain ⟨j,hj,p,grid⟩ := tail_grid hx n
  let B : Finset ℂ := {(parameter (x n) l m j : ℂ)}
  have hp : B.card ≤ 1 := by simp [B]
  have cut := exactCount_cut (B:=B) k f band
    (show l*j ≤ duration l n from Nat.mul_le_mul_left _ hj) le_rfl
    (p.obstruct hx.lower hx.upper hx.rises f hr)
  have le := (best_le _ hp).trans ((mode.sandwich k C B band bp).2.trans cut)
  apply (Nat.cast_le.mpr le).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [(abs_le.mp grid).2]) k

/-- The same bounded error after restricting those levels to the full band. -/
theorem tail_grid_in_band (hz : z ≤ 1) (n : ℕ) :
    ∃ j ≤ 4^n, Periodic (x n) l m j (4^n) ∧
      |((levels (low x l n) (min (high x l n) (bits (step^[l*j] (x n))))).card:ℝ) -
        z * velocity l m * duration l n| ≤ 4*l+5+velocity l m*l := by
  obtain ⟨j,hj,p,grid⟩ := tail_grid hx n
  refine ⟨j,hj,p,?_⟩
  rcases le_total (bits (step^[l*j] (x n))) (high x l n) with e|e
  · rwa [min_eq_right e]
  rw [min_eq_left e,abs_le]
  have sub : levels (low x l n) (high x l n) ⊆
      levels (low x l n) (bits (step^[l*j] (x n))) := by
    intro i hi
    obtain ⟨a,b⟩ := mem_levels.mp hi
    exact mem_levels.mpr ⟨a,b.trans_le e⟩
  have ct : ((levels (low x l n) (high x l n)).card:ℝ) ≤
      (levels (low x l n) (bits (step^[l*j] (x n)))).card :=
    Nat.cast_le.mpr (card_le_card sub)
  have le := mul_le_of_le_one_left
    (mul_nonneg hx.rises.le (Nat.cast_nonneg (duration l n))) hz
  have lp := mul_nonneg hx.rises.le (Nat.cast_nonneg l)
  constructor <;> linarith [(abs_le.mp (full_grid hx n)).1,(abs_le.mp grid).2]

theorem eventually_upper (mode : Mode) (k : ℕ) (f : FullFormat C)
    (bp : ∀ᶠ n in atTop, 0 ≤ β n)
    (hr : ∀ᶠ n in atTop, ∀ r, Offset C (β n*duration l n) (phase l m r))
    {u : ℝ} (hu : (z * velocity l m)^k < u) :
    ∀ᶠ n in atTop, mode.rate k C (x n) (duration l n)
      (low x l n) (high x l n) 1 (β n) < u := by
  have err := (duration_large hx.positive).const_div_atTop (4*l+5+velocity l m*l)
  have hi := ((tendsto_const_nhds (x:=z*velocity l m)).add err).pow k
  rw [add_zero] at hi
  filter_upwards [hi.eventually (gt_mem_nhds hu),bp,hr,eventually_band hx,
    (duration_large hx.positive).eventually (eventually_gt_atTop 0)]
    with n hn hb hp hband p
  have le := upper_count hx mode k f n hband hb hp
  unfold Mode.rate
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right le (pow_nonneg p.le k))
  rw [← div_pow,add_div,mul_div_cancel_right₀ _ p.ne']
  exact hn

theorem full_grow : Tendsto (fun n => (levels (low x l n) (high x l n)).card) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  refine ((full_limit hx).pos_mul_atTop hx.rises (duration_large hx.positive)).congr' ?_
  filter_upwards [(duration_large hx.positive).eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_cancel₀ _ hn.ne'

theorem fraction_of_rate (mode : Mode) (k : ℕ) (C : Format)
    (hr : Tendsto (fun n => mode.rate k C (x n) (duration l n)
      (low x l n) (high x l n) 1 (β n)) atTop (𝓝 ((z * velocity l m)^k))) :
    Tendsto (fraction mode k C x l β) atTop (𝓝 (z^k)) := by
  have p := pow_ne_zero k hx.rises.ne'
  have e := hr.div ((full_limit hx).pow k) p
  rw [mul_pow,mul_div_cancel_right₀ _ p] at e
  apply e.congr'
  filter_upwards [(duration_large hx.positive).eventually (eventually_gt_atTop 0)] with n hn
  simp only [Mode.rate,fraction,Pi.div_apply]
  rw [div_pow,div_div_div_cancel_right₀ (pow_ne_zero k hn.ne')]

end Crossings.Tail
