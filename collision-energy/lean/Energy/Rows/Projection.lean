module

public import Energy.Rows.Table

@[expose] public section

/-!
# Selecting a coarser ternary class

The masked odd branch descends one ternary digit. Its preimage is admissible exactly on the class 2 modulo 3.
-/

namespace Energy

open Finset Function

noncomputable section

def slice (d v : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  if x%3^d = v%3^d then f x else 0

variable {d D x v : ℕ} {f : ℕ → ℝ}

lemma slice_periodic (h : d ≤ D) (hf : Periodic f (3^D)) (v : ℕ) :
    Periodic (slice d v f) (3^D) := by
  intro x
  have he := Nat.ModEq.of_dvd (pow_dvd_pow 3 h)
    (show x+3^D ≡ x [MOD 3^D] from Nat.add_mod_right _ _)
  rw [slice,slice,hf x,show (x+3^D)%3^d = x%3^d from he]

lemma slice_double (d v x : ℕ) (f : ℕ → ℝ) :
    slice d v (fun i => f (2*i)) x = slice d (2*v) f (2*x) := by
  have h : (2*x)%(3^d) = (2*v)%(3^d) ↔ x%(3^d) = v%(3^d) := congr_double d x v
  simp only [slice,h]

lemma pre_congr (hx : x%3 = 2) (hv : v%3 = 2) :
    x ≡ v [MOD 3^(d+1)] ↔ pre x ≡ pre v [MOD 3^d] := by
  rw [← congr_double,← pre_eq hx,← pre_eq hv]
  constructor
  · intro h
    have ht := Nat.ModEq.add_right_cancel' 1 h
    rw [pow_succ'] at ht
    exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) ht
  intro h
  rw [pow_succ']
  exact (h.mul_left' 3).add_right 1

lemma slice_branch (d v : ℕ) (f : ℕ → ℝ) :
    slice (d+1) v (branch f) =
      if v%3 = 2 then branch (slice d (pre v) f) else (fun _ => 0) := by
  funext x
  by_cases hx : x%3 = 2
  · by_cases hv : v%3 = 2
    · have he : x%3^(d+1) = v%3^(d+1) ↔ pre x%3^d = pre v%3^d := pre_congr hx hv
      simp only [ite_eq_left hv,branch,slice,ite_eq_left hx,he]
    have he : x%3^(d+1) ≠ v%3^(d+1) := by
      intro h
      have hu : x%3 = v%3 := Nat.ModEq.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero d))
        (show x ≡ v [MOD 3^(d+1)] from h)
      exact hv (hu.symm.trans hx)
    simp [slice,he,hv]
  by_cases hv : v%3 = 2 <;> simp [slice,branch,hv,hx]

end

end Energy

/-!
# Exact projection onto a coarser ternary row

The projected probabilities satisfy the same two-branch recursion. Periodic uniqueness identifies every coarse marginal.
-/

namespace Energy

open Finset Function

noncomputable section

def marginal (D d v : ℕ) :=
  ∑ i ∈ range (3^D), slice d v (prob D) i

variable {d D : ℕ}

lemma marginal_periodic (D d : ℕ) : Periodic (marginal D d) (3^d) := by
  intro v
  simp only [marginal,slice,Nat.add_mod_right]

lemma sum_mask_branch (hd : d ≤ D) (v : ℕ) :
    ∑ i ∈ range (3^(D+1)), slice (d+1) v (branch (prob D)) i =
    branch (marginal D d) v := by
  rw [slice_branch]
  by_cases h : v%3 = 2
  · rw [ite_eq_left h]
    conv_rhs => rw [branch,ite_eq_left h]
    exact sum_branch (slice_periodic hd (prob_periodic D) (pre v))
  simp [h,branch]

lemma marginal_eq (hd : d ≤ D) (v : ℕ) :
    marginal (D+1) (d+1) v =
      (1/2)*marginal (D+1) (d+1) (2*v) + (1/2)*branch (marginal D d) v := by
  have h (i : ℕ) :
      slice (d+1) v (prob (D+1)) i =
        (1/2)*slice (d+1) (2*v) (prob (D+1)) (2*i) +
        (1/2)*slice (d+1) v (branch (prob D)) i := by
    rw [← slice_double,slice,slice,slice,prob_eq D i]
    split <;> ring
  rw [marginal,sum_congr rfl (fun i _ => h i),sum_add_distrib,← mul_sum,← mul_sum,
    sum_double (slice_periodic (Nat.succ_le_succ hd) (prob_periodic (D+1)) (2*v)),sum_mask_branch hd]
  rfl

theorem projection (hd : d ≤ D) : marginal D d = prob d := by
  induction d generalizing D with
  | zero =>
    funext v
    simp only [marginal,slice,pow_zero,Nat.mod_one,ite_true,prob_sum,prob_zero]
  | succ d ih =>
    cases D with
    | zero => omega
    | succ D =>
      have he := Nat.le_of_succ_le_succ hd
      apply rho_unique (marginal_periodic _ _) (prob_periodic _)
      intro v
      rw [marginal_eq he v,prob_eq d v,ih he]
      ring

end

end Energy

/-! Mass of the geometric digit recursion. -/

namespace Energy
open Finset Real
noncomputable section

theorem ternary_geometric (m v : ℕ) :
    rho m v = (3:ℝ)^m * offset m v := by
  rw [offset_eq, prob, mul_div_cancel₀ _ (by positivity : (3:ℝ)^m ≠ 0)]

theorem ternary_double (d v : ℕ) :
    rho d (2*v) ≤ 2*rho d v := by
  cases d with
  | zero => simp
  | succ d =>
    have h := rho_eq d v
    have t : 0 ≤ branch (rho d) v := by
      unfold branch
      split
      · exact rho_nonneg _ _
      exact le_rfl
    linarith

theorem ternary_branch (d : ℕ) {v : ℕ} (hv : v%3 = 2) :
    3*rho d (pre v) ≤ 2*rho (d+1) v := by
  have h := rho_eq d v
  rw [branch, ite_eq_left hv] at h
  linarith [rho_nonneg (d+1) (2*v)]

theorem ternary_unit_pos (d : ℕ) {v : ℕ} (hv : v%3 ≠ 0) : 0 < rho d v := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    have step (u : ℕ) (hu : u%3 = 2) : 0 < rho (d+1) u := by
      by_cases h : pre u % 3 = 0
      · have h' : pre (2*(2*u)) % 3 ≠ 0 := by unfold pre at *; omega
        have ht := ternary_branch d (v := 2*(2*u)) (by omega)
        linarith [ih h', ternary_double (d+1) u, ternary_double (d+1) (2*u)]
      linarith [ih h, ternary_branch d hu]
    by_cases h : v%3 = 2
    · exact step v h
    linarith [step (2*v) (by omega), ternary_double (d+1) v]

end
end Energy

/-! The mixed product and the increment. -/

namespace Energy
open Finset Function
noncomputable section

def rowMean (d : ℕ) (f : ℕ → ℝ) : ℝ := (∑ v ∈ range (3^d), f v) / 3^d

def collision (d : ℕ) := rowMean d (fun v => (rho d v)^2)

def interaction (d : ℕ) :=
  rowMean d (fun v => rho d v * rho (d+1) (3*v+1))

theorem square_step {d : ℕ} {a b : ℕ → ℝ}
    (ha : Periodic a (3^d)) (hb : Periodic b (3^(d+1)))
    (he : ∀ v, b v = (1/2)*b (2*v) + (3/2)*branch a v) :
    rowMean (d+1) (fun v => b v ^ 2) - rowMean d (fun v => a v ^ 2) =
    (2/3)*rowMean d (fun v => a v * b (3*v+1)) := by
  have p : Periodic (fun v => a v * b (3*v+1)) (3^d) := by
    intro v
    dsimp
    rw [ha v, mul_add, ← pow_succ', add_right_comm, hb]
  have h (v : ℕ) :
      4 * b v ^ 2 = b (2*v) ^ 2 + 9 * branch (fun i => a i ^ 2) v +
        6 * branch (fun i => a i * b (3*i+1)) v := by
    rw [he v]
    by_cases hv : v%3 = 2
    · simp only [branch, ite_eq_left hv, pre_eq hv]
      ring
    simp only [branch, ite_eq_right hv]
    ring
  have hr {n : ℕ} {f : ℕ → ℝ} (hf : Periodic f (3^n)) :
      Periodic (fun v => f v ^ 2) (3^n) := by
    intro v
    dsimp
    rw [hf]
  have hs := sum_congr (s₁ := range (3^(d+1))) rfl fun v _ => h v
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_double (hr hb), sum_branch (hr ha), sum_branch p] at hs
  unfold rowMean
  rw [pow_succ (3:ℝ) d]
  field_simp
  linarith

theorem collision_step (d : ℕ) :
    collision (d+1) - collision d = (2/3)*interaction d :=
  square_step (rho_periodic d) (rho_periodic _) (rho_eq d)

@[simp] theorem collision_zero : collision 0 = 1 := by simp [collision, rowMean]

end
end Energy

/-! Orthogonality across levels. -/

namespace Energy
open Finset Function
noncomputable section

theorem rowMean_project {D d : ℕ} (h : d ≤ D) {f : ℕ → ℝ}
    (hf : Periodic f (3^d)) :
    rowMean D (fun v => rho D v * f v) =
    rowMean d (fun v => rho d v * f v) := by
  have test (n : ℕ) :
      rowMean n (fun v => rho n v * f v) =
        ∑ v ∈ range (3^n), prob n v * f v := by
    unfold rowMean prob
    rw [sum_div]
    refine sum_congr rfl fun v _ => ?_
    ring
  have mask (v : ℕ) :
      ∑ i ∈ range (3^d), slice d i (prob D) v * f i = prob D v * f v := by
    have hl : v%3^d < 3^d := Nat.mod_lt _ (by positivity)
    rw [sum_eq_single_of_mem (v%3^d) (mem_range.mpr hl)]
    · simp only [slice, Nat.mod_eq_of_lt hl, ite_true, hf.map_mod_nat v]
    intro i hi hi'
    rw [slice, Nat.mod_eq_of_lt (mem_range.mp hi), ite_eq_right (Ne.symm hi'), zero_mul]
  rw [test D, test d, ← projection h]
  unfold marginal
  simp only [sum_mul]
  rw [sum_comm (s := range (3^d))]
  exact sum_congr rfl fun v _ => (mask v).symm

theorem rowMean_succ {d : ℕ} {f : ℕ → ℝ} (hf : Periodic f (3^d)) :
    rowMean (d+1) f = rowMean d f := by
  have hu (x : ℕ) : f (3^d+x) = f x := by rw [add_comm, hf]
  have hv (x : ℕ) : f (3^d+3^d+x) = f x := by rw [add_assoc, hu, hu]
  unfold rowMean
  rw [show (3:ℕ)^(d+1) = 3^d+3^d+3^d by rw [pow_succ]; omega,
      sum_range_add, sum_range_add, pow_succ (3:ℝ)]
  simp only [hu, hv]
  ring

theorem rowMean_stable {D d : ℕ} (h : d ≤ D) {f : ℕ → ℝ}
    (hf : Periodic f (3^d)) : rowMean D f = rowMean d f := by
  induction D, h using Nat.le_induction with
  | base => rfl
  | succ D hd ih =>
    exact (rowMean_succ (periodic_upgrade hf (pow_dvd_pow 3 hd))).trans ih

theorem collision_difference {D d : ℕ} (h : d ≤ D) :
    rowMean D (fun v => (rho D v - rho d v)^2) = collision D - collision d := by
  have e : rowMean D (fun v => rho D v * rho d v) = collision d := by
    rw [rowMean_project h (rho_periodic d)]
    simp only [collision, sq]
  have p : Periodic (fun v => rho d v ^ 2) (3^d) := by
    intro v
    dsimp
    rw [rho_periodic]
  have a : rowMean D (fun v => rho d v ^ 2) = collision d := rowMean_stable h p
  have t (v : ℕ) : (rho D v - rho d v)^2 =
      rho D v ^ 2 - 2 * (rho D v * rho d v) + rho d v ^ 2 := by ring
  simp only [t, rowMean, sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div,
      mul_div_assoc] at *
  unfold collision rowMean at *
  linarith

theorem collision_cross_difference (d : ℕ) :
    rowMean (d+1) (fun v => (rho (d+1) v - rho d v)^2) = (2/3)*interaction d :=
  (collision_difference d.le_succ).trans (collision_step d)


def rowDiff (d v : ℕ) := rho (d+1) v - rho d v

theorem rowDiff_periodic (d : ℕ) : Periodic (rowDiff d) (3^(d+1)) := by
  intro v
  rw [rowDiff, rho_periodic, rho_upgrade d.le_succ v, rowDiff]

theorem rowDiff_step (d v : ℕ) :
    rowDiff (d+1) v = (1/2)*rowDiff (d+1) (2*v) + (3/2)*branch (rowDiff d) v := by
  unfold rowDiff
  rw [rho_eq (d+1) v, rho_eq d v]
  unfold branch
  split <;> ring

/-- The second difference involves only adjacent signed differences. -/
theorem collision_second_difference (d : ℕ) :
    collision (d+2) - 2 * collision (d+1) + collision d =
      (2/3)*rowMean (d+1) (fun v => rowDiff d v * rowDiff (d+1) (3*v+1)) := by
  rw [← square_step (rowDiff_periodic d) (rowDiff_periodic (d+1)) (rowDiff_step d)]
  unfold rowDiff
  rw [collision_difference (d+1).le_succ, collision_difference d.le_succ]
  ring


end
end Energy
