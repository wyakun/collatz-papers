module

public import Energy.Edge.Operator
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-! The failure count before n successes of bias 3/4. The first-step
recursion defines the distribution without sampling or truncation. -/

@[expose] public section
namespace Energy.Increment
noncomputable section
open Finset Real

def nb : ℕ → ℕ → ℝ
  | 0, j => if j=0 then 1 else 0
  | n+1, 0 => 3/4 * nb n 0
  | n+1, j+1 => 1/4 * nb (n+1) j + 3/4 * nb n (j+1)
termination_by n j => n+j

lemma nb_zero (j : ℕ) : nb 0 j = if j=0 then 1 else 0 := by rw [nb]

lemma nb_first (n : ℕ) : nb (n+1) 0 = 3/4 * nb n 0 := by rw [nb]

lemma nb_next (n j : ℕ) :
    nb (n+1) (j+1) = 1/4 * nb (n+1) j + 3/4 * nb n (j+1) := by rw [nb]

theorem nb_bounds (n j : ℕ) : 0 ≤ nb n j ∧ nb n j ≤ (3/2)^n * (1/2)^j := by
  induction n generalizing j with
  | zero =>
    rw [nb_zero]
    split
    · subst j; norm_num
    exact ⟨le_rfl,by positivity⟩
  | succ n ih =>
    induction j with
    | zero =>
      obtain ⟨ha,hb⟩ := ih 0
      rw [nb_first,pow_succ]
      constructor <;> linarith
    | succ j hj =>
      obtain ⟨ha,hb⟩ := ih (j+1)
      rw [nb_next,pow_succ,pow_succ]
      rw [pow_succ] at hb
      rw [pow_succ] at hj
      constructor <;> linarith [hj.1,hj.2]

lemma nb_nn (n j : ℕ) : 0 ≤ nb n j := (nb_bounds _ _).1

def expect (n : ℕ) (f : ℕ → ℝ) := ∑' j, nb n j * f j

def Fits (n : ℕ) (f : ℕ → ℝ) : Prop := Summable (fun j => nb n j * f j)

lemma fits_power (n k : ℕ) : Fits n (fun j => (j:ℝ)^k) := by
  have he := summable_pow_mul_geometric_of_norm_lt_one k
    (by norm_num : ‖(1:ℝ)/2‖ < 1)
  apply (he.mul_left (((3:ℝ)/2)^n)).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nb_nn _ _) (by positivity))]
  apply (mul_le_mul_of_nonneg_right (nb_bounds n j).2
    (by positivity : (0:ℝ) ≤ (j:ℝ)^k)).trans_eq
  ring

variable {n : ℕ} {f g : ℕ → ℝ}

lemma fits_one (n : ℕ) : Fits n (fun _ => 1) := by simpa using fits_power n 0
lemma fits_id (n : ℕ) : Fits n (fun j => j) := by simpa using fits_power n 1

lemma Fits.add (h : Fits n f) (k : Fits n g) : Fits n (fun j => f j + g j) := by
  unfold Fits
  simp only [mul_add]
  exact Summable.add h k

lemma Fits.sub (h : Fits n f) (k : Fits n g) : Fits n (fun j => f j - g j) := by
  unfold Fits
  simp only [mul_sub]
  exact Summable.sub h k

lemma Fits.mul (h : Fits n f) (a : ℝ) : Fits n (fun j => a*f j) := by
  unfold Fits at *
  simp only [mul_left_comm _ a]
  exact h.mul_left a

lemma fits_const (n : ℕ) (a : ℝ) : Fits n (fun _ => a) := by
  simpa only [mul_one] using (fits_one n).mul a

lemma exp_zero (f : ℕ → ℝ) : expect 0 f = f 0 := by
  simp [expect,nb_zero,ite_mul]

lemma exp_add (h : Fits n f) (k : Fits n g) :
    expect n (fun j => f j + g j) = expect n f + expect n g := by
  unfold expect
  simp only [mul_add]
  exact h.tsum_add k

lemma exp_sub (h : Fits n f) (k : Fits n g) :
    expect n (fun j => f j - g j) = expect n f - expect n g := by
  unfold expect
  simp only [mul_sub]
  exact h.tsum_sub k

lemma exp_mul (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    expect n (fun j => a*f j) = a*expect n f := by
  unfold expect
  simp only [mul_left_comm _ a, tsum_mul_left]

lemma exp_le (h : Fits n f) (k : Fits n g) (hl : ∀ j, f j ≤ g j) :
    expect n f ≤ expect n g :=
  Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (hl j) (nb_nn _ _)) h k

lemma recursion {f : ℕ → ℝ} {n : ℕ} (hi : Fits (n+1) f) (hl : Fits n f)
    (hs : Fits (n+1) (fun j => f (j+1))) :
    4*expect (n+1) f = expect (n+1) (fun j => f (j+1)) + 3*expect n f := by
  unfold Fits at *
  have he : (∑' j : ℕ, nb (n+1) (j+1) * f (j+1)) =
      (1/4)*(∑' j, nb (n+1) j * f (j+1)) + (3/4)*(∑' j, nb n (j+1)*f (j+1)) := by
    have hh := (summable_nat_add_iff 1).mpr hl
    rw [← tsum_mul_left,← tsum_mul_left,← (hs.mul_left (1/4)).tsum_add (hh.mul_left (3/4))]
    apply tsum_congr
    intro j
    rw [nb_next]
    ring
  unfold expect
  rw [hi.tsum_eq_zero_add,hl.tsum_eq_zero_add,he,nb_first]
  ring

theorem total (n : ℕ) : expect n (fun _ => 1) = 1 := by
  induction n with
  | zero => exact exp_zero _
  | succ n ih =>
    have h := recursion (fits_one (n+1)) (fits_one _) (fits_one _)
    linarith

lemma exp_const (n : ℕ) (a : ℝ) : expect n (fun _ => a) = a := by
  simpa only [mul_one,total] using exp_mul n a (fun _ => 1)

theorem average (n : ℕ) : expect n (fun j => j) = n/3 := by
  induction n with
  | zero => simp [exp_zero]
  | succ n ih =>
    have hs : Fits (n+1) (fun j : ℕ => ((j+1:ℕ):ℝ)) := by
      simp only [Nat.cast_add,Nat.cast_one]
      exact (fits_id _).add (fits_one _)
    have h := recursion (fits_id _) (fits_id n) hs
    simp only [Nat.cast_add,Nat.cast_one,exp_add (fits_id _) (fits_one _),total] at h
    push_cast; linarith

theorem second (n : ℕ) : expect n (fun j => (j:ℝ)^2) = ((n:ℝ)^2+4*n)/9 := by
  induction n with
  | zero => simp [exp_zero]
  | succ n ih =>
    have he : (fun j : ℕ => ((j+1:ℕ):ℝ)^2) =
        fun j : ℕ => ((j:ℝ)^2+2*j)+1 := by funext; push_cast; ring
    have hu := (fits_power (n+1) 2).add ((fits_id _).mul 2)
    have ht : Fits (n+1) (fun j : ℕ => ((j+1:ℕ):ℝ)^2) := he.symm ▸ hu.add (fits_one _)
    have h := recursion (fits_power _ 2) (fits_power n 2) ht
    rw [he,exp_add hu (fits_one _),exp_add (fits_power _ 2) ((fits_id _).mul 2),
      exp_mul,average,total] at h
    push_cast at h ⊢
    linarith

theorem nb_formula (n j : ℕ) :
    nb (n+1) j = ((n+j).choose j:ℝ) * (3/4)^(n+1) * (1/4)^j := by
  induction n generalizing j with
  | zero =>
    induction j with
    | zero => norm_num [nb]
    | succ j ih =>
      rw [nb_next,ih,nb_zero]
      simp only [Nat.zero_add,Nat.choose_self,Nat.succ_ne_zero,ite_false,Nat.cast_one,pow_succ]
      ring
  | succ n ih =>
    induction j with
    | zero =>
      rw [nb_first,ih]
      simp only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,pow_succ,pow_zero]
      ring
    | succ j hj =>
      rw [nb_next,hj,ih,show n+1+(j+1)=n+1+j+1 by omega,
        Nat.choose_succ_succ',show n+(j+1)=n+1+j by omega]
      push_cast
      rw [pow_succ (3/4:ℝ) (n+1),pow_succ (1/4:ℝ) j]
      ring

lemma nb_ratio (n j : ℕ) :
    4*((j:ℝ)+1)*nb n (j+1) = ((n:ℝ)+j)*nb n j := by
  cases n with
  | zero =>
    cases j <;> simp [nb_zero]
  | succ n =>
    have he := Nat.add_one_mul_choose_eq (n+j) j
    have hr : ((n:ℝ)+j+1) * (n+j).choose j =
        ((n+j+1).choose (j+1):ℝ)*((j:ℝ)+1) := by exact_mod_cast he
    rw [nb_formula,nb_formula,show n+(j+1)=n+j+1 by omega,pow_succ (1/4:ℝ)]
    push_cast
    linarith [congrArg (fun r : ℝ => r*(3/4)^(n+1)*(1/4)^j) hr]

/-! Standardization of the count on the lattice. -/

def r (n : ℕ) := (2 * √(n:ℝ))⁻¹
def point (n j : ℕ) := r n * ((n:ℝ)-3*j)
lemma r_pos {n : ℕ} (hn : 0 < n) : 0 < r n := by unfold r; positivity

lemma r_sq {n : ℕ} (hn : 0 < n) : (r n)^2 * (4*n) = 1 := by
  rw [r,inv_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

lemma next_point (n j : ℕ) : point n (j+1) = point n j - 3*r n := by
  unfold point
  push_cast; ring

lemma point_fits (n : ℕ) : Fits n (point n) :=
  ((fits_const _ _).sub ((fits_id _).mul _)).mul _

lemma point_mean (n : ℕ) : expect n (point n) = 0 := by
  unfold point
  rw [exp_mul,exp_sub (fits_const _ _) ((fits_id _).mul _),exp_const,exp_mul,average]
  ring

lemma point_second {n : ℕ} (hn : 0 < n) :
    Fits n (fun j => point n j ^ 2) ∧ expect n (fun j => point n j ^ 2) = 1 := by
  have he : (fun j => point n j ^ 2) = (fun j : ℕ =>
      r n ^ 2 * ((9*(j:ℝ)^2 - (6*n)*j) + (n:ℝ)^2)) := by
    funext j
    rw [point]
    ring
  rw [he]
  have hi := ((fits_power n 2).mul 9).sub ((fits_id n).mul (6*n))
  have hu := hi.add (fits_const n ((n:ℝ)^2))
  refine ⟨hu.mul _,?_⟩
  rw [exp_mul,exp_add hi (fits_const _ _),exp_sub ((fits_power _ _).mul _) ((fits_id _).mul _),
    exp_mul,exp_mul,second,average,exp_const]
  convert r_sq hn using 1
  ring

end
end Energy.Increment
