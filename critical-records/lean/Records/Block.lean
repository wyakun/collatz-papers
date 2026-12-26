module

public import Records.Numerator
public import Collatz.Exchange.FreeBlock
public import Collatz.Exchange.Deviation
public import Collatz.Rates.Slope

/-! One free segment. We use a closed arc for the upper bound, including
both endpoints. The count is kept in the probability, even off the
central range. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Exchange Exchange.FreeWord Matching Matching.Fibres
open Conditioning Fourier Filter Finset Classical Real
open GapLaw (radius radius_pos)

noncomputable section

structure Cut where
  b : ℕ
  h : ℕ
  shift : ℝ
  width : ℝ

def Cut.hit (i : Cut) (n C : ℕ) :=
  Sample.rotate (Interior.angle (n+i.h) i.b C) i.shift ≤ i.width

def central (d s : ℕ) : Prop :=
  (1:ℝ)/4*d ≤ s ∧ (s:ℝ) ≤ (1-1/4)*d

/-- Uniform estimate on a fixed slice. Both the rotation and the two
exponents can be chosen after the count is known. -/
def FreeAt (B v : ℝ) (d : ℕ) : Prop :=
  ∀ s : ℕ, s ≤ d → central d s → ∀ h p : ℕ, (h:ℝ) ≤ B*d → (p:ℝ) ≤ B*d →
    ∀ z w : ℝ, 1/radius v d ≤ w → w ≤ 1 →
      fixed s (fun b : Bits d =>
        if Sample.rotate ((localWord d (pad b)).X s h p) z ≤ w then 1 else 0) ≤ 2*w

lemma pad_average {d s : ℕ} (ht : s ≤ d) (f : Word → ℝ) :
    fixed s (fun b : Bits d => f (pad b)) =
    (sample (Nat.succ_pos s) (Nat.succ_le_succ ht)).mean f := by
  rw [Opportunities.by_total, fixed, fixed]
  congr 1
  apply Fintype.sum_equiv (⟨revBits,revBits,rev_rev,rev_rev⟩ : Equiv.Perm (Bits d))
  intro w
  change _ = if count (revBits w) = s then f (Opportunities.place (revBits w)) else 0
  rw [count_rev]
  rfl

theorem free_at_large (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) {B : ℝ} (hB : 0 < B) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ d : ℕ in atTop, FreeAt B v d := by
  obtain ⟨u,v,C,_,hv,_,H⟩ := conditional_free lines logs
    (show (0:ℝ) < 1/4 by norm_num) hB (show (0:ℝ) < 1 by norm_num)
  refine ⟨v,hv,?_⟩
  filter_upwards [H, Precision.make_small (A := 1) one_pos one_pos C] with d hd hc
  intro s ht hs h p hh hp z w hl hu
  obtain ⟨J,_,hJ⟩ := hd s hs.1 hs.2
  let g : Word → Unit := fun _ => ()
  obtain ⟨e,_,hm,hw⟩ := hJ h p hh hp Unit g (fun _ _ _ => rfl)
  let P : Word → Prop := fun W => Sample.rotate ((localWord d W).X s h p) z ≤ w
  have hpos := (one_div_pos.mpr (radius_pos v d)).le.trans hl
  have hpt (t : Cell (s+1) (d+1) g) :
      (law g t).prob P ≤ w + w * e t := by
    have hx := hw t (fun W => (localWord d W).X s h p) (by
      intro W _; rw [sub_self,abs_zero]; positivity)
    have h₁ := hx.2 0 w z le_rfl hl (by simpa using hu) P
      (fun W _ _ hb => by simpa [P] using hb.le)
      (fun W _ hW => ⟨(Sample.rotate_bounds _ _).1,by simpa [P] using hW⟩)
    linarith only [(le_abs_self _).trans h₁]
  rw [pad_average ht (fun W => if P W then 1 else 0),
      ← average (Nat.succ_pos s) (Nat.succ_le_succ ht) g]
  calc
    _ ≤ ∑ t, mass g t * (w + w * e t) :=
      sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hpt t) (mass_nonneg _ _))
    _ = w * (∑ t : Cell (s+1) (d+1) g, mass g t) +
        w * (∑ t, mass g t * e t) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      ring
    _ ≤ 2*w := by
      rw [mass_one (Nat.succ_pos s) (Nat.succ_le_succ ht)]
      linarith only [mul_le_mul_of_nonneg_left (hm.trans hc) hpos]

def fee (d s : ℕ) (w : ℝ) :=
  atom slope d s * (2*w) + if central d s then 0 else atom slope d s

lemma fee_nonneg (d s : ℕ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ fee d s w := by
  have := atom_nonneg slope_bias d s
  unfold fee
  split <;> positivity

lemma atom_integral (d : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ range (d+1), atom slope d s * f s =
      E slope (fun x : Bits d => f (count x)) := by
  simp only [atom,prob,E,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single_of_mem (count w) (mem_range.mpr (Nat.lt_succ_of_le (count_le w)))]
  · simp
  intro i _ hi
  simp [Ne.symm hi]

def rare (d : ℕ) := 2 * exp (-2*((1:ℝ)/60)^2*d)

theorem fee_sum (d : ℕ) (w : ℝ) (hw : rare d ≤ w) :
    ∑ s ∈ range (d+1), fee d s w ≤ 3*w := by
  let f (s : ℕ) : ℝ := 2*w + if central d s then 0 else 1
  have he (s : ℕ) : fee d s w = atom slope d s * f s := by
    unfold fee f
    split <;> ring
  simp_rw [he]
  rw [atom_integral]
  have hk := alarm_mean (n := d) (s := d) slope_bias (le_refl d)
    (mul_le_of_le_one_left (Nat.cast_nonneg _) slope_bias.2.le)
    (show (0:ℝ) < 1/60 by norm_num) (by norm_num)
  calc
    _ ≤ E slope (fun x : Bits d => 2*w + alarm slope (1/60) d d x) := by
      apply E_mono slope_bias
      intro x
      apply add_le_add le_rfl
      split
      · exact alarm_nn _ _ _ _ _
      rename_i h
      apply alarm_bad (by norm_num)
      intro hx
      apply h
      rw [quiet,abs_le] at hx
      unfold central count
      have h₁ := mul_le_mul_of_nonneg_right slope_bounds.1.le (Nat.cast_nonneg (α := ℝ) d)
      have h₂ := mul_le_mul_of_nonneg_right slope_bounds.2.le (Nat.cast_nonneg (α := ℝ) d)
      constructor <;> linarith only [hx,h₁,h₂,Nat.cast_nonneg (α := ℝ) d]
    _ ≤ 3*w := by
      rw [E_add,E_const]
      linarith only [hk.trans hw]

lemma rotate_twice (x y z : ℝ) :
    Sample.rotate (Sample.rotate x y) z = Sample.rotate x (y+z) := by
  change Int.fract (Int.fract (x+y) + z) = Int.fract (x+(y+z))
  rw [Int.fract_fract_add,add_assoc]

/-- No condition at either end of the segment. The price of a noncentral
count will be paid once, in fee_sum. -/
theorem segment {d s : ℕ} {B v : ℝ} (hF : FreeAt B v d) (hs : s ≤ d)
    (hd : 0 < d) (a c u p D : ℕ) (i : Cut) (hb : i.b = u+d+p)
    (ha : ((a+i.h:ℕ):ℝ) ≤ B*d) (hp : (p:ℝ) ≤ B*d)
    (hl : 1/radius v d ≤ i.width) (hu : i.width ≤ 1) :
    prob slope (fun y : Bits d => count y = s ∧
       i.hit (a+s+c) (D + N u * M c * num y)) ≤ fee d s i.width := by
  have hw := (one_div_pos.mpr (radius_pos v d)).le.trans hl
  by_cases h : central d s
  · have hs₀ : 0 < s := by
      have := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/4*d) h.1
      exact_mod_cast this
    let z := Interior.angle (a+s+c+i.h) (u+d+p) D + i.shift
    rw [fee,ite_eq_left h,add_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hF s hs h (a+i.h) p ha hp z i.width hl hu)
      (atom_nonneg slope_bias d s))
    rw [conditional slope hs,prob]
    apply E_mono slope_bias
    intro y
    by_cases hy : count y = s
    · have hm : pad y ∈ words (s+1) (d+1) := hy ▸ pad_mem y
      simp only [Cut.hit,hb,num,hy,true_and,ite_true,
        Interior.block hs₀ (local_end hm),rotate_twice,z]
      exact le_rfl
    simp [hy]
  rw [fee,ite_eq_right h]
  apply le_add_of_nonneg_of_le (mul_nonneg (atom_nonneg slope_bias d s) (by positivity))
  exact prob_mono slope_bias (fun _ hy => hy.1)

end
end Collatz.B2
