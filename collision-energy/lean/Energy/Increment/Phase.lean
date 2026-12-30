module

public import Energy.Increment.Grid
public import Energy.Increment.Kernel

@[expose] public section

/-! Passing from lattice points to arbitrary strict cuts. The remainder
is taken on a half-open interval, including zero at an atom. -/

namespace Energy.Increment.Grid
open Height Gaussian Real Finset
noncomputable section

def phase (x : ℝ) := (3/2)*Int.fract (x/(3/2))

lemma phase_bounds (x : ℝ) : 0 ≤ phase x ∧ phase x < 3/2 := by
  unfold phase
  refine ⟨mul_nonneg (by norm_num) (Int.fract_nonneg _),?_⟩
  linarith only [Int.fract_lt_one (x/(3/2))]

lemma phase_le (x : ℝ) : |phase x| ≤ 2 := by
  rw [abs_of_nonneg (phase_bounds _).1]
  linarith [(phase_bounds x).2]

lemma phase_translate (x : ℝ) (j : ℤ) : phase (x + 3/2*j) = phase x := by
  rw [phase,show (x+3/2*j)/(3/2) = x/(3/2)+j by ring,Int.fract_add_intCast]
  rfl

lemma phase_select (x y : ℝ) :
    ∃ z : ℝ, |z-x| ≤ 2 ∧ ∀ u, phase (z+u) = phase (y+u) := by
  let i : ℤ := ⌊(x-y)/(3/2)⌋
  refine ⟨y+3/2*i,?_,fun u => ?_⟩
  · have he : y+3/2*i-x = -phase (x-y) := by unfold i phase Int.fract;ring
    rw [he,abs_neg]
    exact phase_le _
  rw [add_right_comm,phase_translate]

def clock (n : ℕ) (x : ℝ) := kernel n (drift*n + sigma*x)

lemma clock_bounds (n : ℕ) (x : ℝ) : 0 ≤ clock n x ∧ clock n x ≤ 1 :=
  kernel_bounds _ _

lemma clock_eq (n : ℕ) (x : ℝ) :
    clock n x = expect n (fun i => if x < n/2-(3/2:ℝ)*i then 1 else 0) := by
  unfold clock kernel
  apply congrArg (expect n)
  funext i
  have he : locValue n i = drift*n + sigma*(n/2-(3/2:ℝ)*i) := by
    rw [locValue,drift_eq,sigma]
    ring
  simp only [flag,he,add_lt_add_iff_left,mul_lt_mul_iff_right₀ sigma_pos]

lemma clock_cell (n j : ℕ) (x : ℝ) (h : (n:ℝ)/2-3/2*j ≤ x)
    (h' : x < (n:ℝ)/2-3/2*j+3/2) : clock n x = cumulative n j := by
  rw [clock_eq,expect,cumulative]
  rw [tsum_eq_sum (s := range j)]
  · apply sum_congr rfl
    intro i hi
    have hj : (i:ℝ) + 1 ≤ j := by exact_mod_cast mem_range.mp hi
    rw [ite_eq_left (by linarith : x < (n:ℝ)/2-3/2*i),mul_one]
  intro i hi
  have hj : (j:ℝ) ≤ i := Nat.cast_le.mpr (not_lt.mp (fun he => hi (mem_range.mpr he)))
  rw [ite_eq_right (by linarith : ¬ x < (n:ℝ)/2-3/2*i),mul_zero]

lemma clock_above (n : ℕ) (x : ℝ) (h : (n:ℝ)/2 ≤ x) : clock n x = 0 := by
  rw [clock_eq,expect]
  rw [tsum_eq_sum (s := ∅),sum_empty]
  intro i _
  have hx : ¬ x < (n:ℝ)/2-3/2*i := by linarith [(Nat.cast_nonneg i : 0 ≤ (i:ℝ))]
  rw [ite_eq_right hx,mul_zero]

lemma round (n : ℕ) (x : ℝ) : let v := x - phase (x-(n:ℝ)/2)
    ((n:ℝ)/2 ≤ v ∧ clock n x = 0) ∨
      ∃ j : ℕ, v = (n:ℝ)/2-(3/2:ℝ)*j ∧ clock n x = cumulative n j := by
  let i : ℤ := ⌊(x-(n:ℝ)/2)/(3/2)⌋
  have he : x - phase (x-(n:ℝ)/2) = n/2 + 3/2*i := by unfold phase Int.fract i;ring
  have hp := phase_bounds (x-(n:ℝ)/2)
  by_cases hi : 0 ≤ i
  · have hi' : (0:ℝ) ≤ i := by exact_mod_cast hi
    left
    exact ⟨by linarith,clock_above _ _ (by linarith [hp.1])⟩
  right
  have hi' : ((-i).toNat:ℝ) = -(i:ℝ) := by
    rw [← Int.cast_neg]
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -i)
  refine ⟨(-i).toNat,by linarith,clock_cell _ _ _ (by linarith [hp.1]) (by linarith [hp.2])⟩

def prediction (n : ℕ) (x : ℝ) := approx (r n) (Edge.unit n*x)

lemma point_eq (n j : ℕ) : Edge.unit n * ((n:ℝ)/2-3/2*j) = point n j := by
  unfold Edge.unit point r
  ring

lemma clock_round : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n → ∀ x,
    |clock n x - prediction n (x-phase (x-n/2))| ≤ A/n := by
  obtain ⟨C,hC,h⟩ := lattice
  obtain ⟨D,hD,hd⟩ := endpoint
  obtain ⟨B,hB,hb⟩ := corr_decay.bound
  let A := C+D+36*(1+B)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A,hA,fun n hn x => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr := r_pos hn
  have hu := Edge.unit_pos hn
  unfold prediction
  by_cases ht : 3*r n ≤ 1/4
  · have he : (r n)^2 ≤ 1/n := by
      rw [le_div_iff₀ hn']
      linarith only [r_sq hn]
    have hg (E : ℝ) (hE : E ≤ A) : E*r n^2 ≤ A/n := by
      exact (mul_le_mul hE he (sq_nonneg _) hA).trans_eq (by ring)
    rcases round n x with ⟨hx,hx'⟩|⟨j,hj,hj'⟩
    · rw [hx',zero_sub,abs_neg]
      apply le_trans _ (hg D (by unfold A;linarith))
      apply (hd n hn ht _ _).1
      rw [← point_eq,Nat.cast_zero,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_left hx hu.le
    rw [hj,hj',point_eq]
    exact (h n hn ht j).trans (hg C (by unfold A;linarith))
  have hl := (lt_of_not_ge ht)
  have hh : (n:ℝ) ≤ 36 := by
    linarith only [mul_le_mul_of_nonneg_right
      (show 1/144 ≤ r n^2 by nlinarith) hn'.le,r_sq hn]
  have hr' : r n ≤ 1 := by
    have hq : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
    rw [r,inv_le_one₀ (by positivity)]
    linarith
  have hx := clock_bounds n x
  generalize Edge.unit n * (x-phase (x-n/2)) = z
  have h1 : |r n*corr z| ≤ B := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans (hb z)
  apply le_trans (b := 1+B) _ ((le_div_iff₀ hn').mpr
    ((mul_le_mul_of_nonneg_left hh (by positivity)).trans (by unfold A;linarith)))
  rw [approx,abs_le]
  constructor <;> linarith [upper_le z,upper_nn z,hx.1,hx.2,abs_le.mp h1]

end
end Energy.Increment.Grid
