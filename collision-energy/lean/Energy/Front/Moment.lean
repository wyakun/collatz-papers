module

public import Energy.Front.Dissipation

@[expose] public section

/-! The first moment of the distance to a logarithmic boundary. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

namespace Evolution
variable (e : Evolution)

def weight (n : ℕ) (v : ℝ) := max (e.top n - v) 0

def weighted (n : ℕ) (v : ℝ) := e.weight n v * e.f n v

def moment (n : ℕ) (x : ℝ) := grid x (e.weighted n) + e.c * e.mass n x

lemma weighted_nn (n : ℕ) (v : ℝ) : 0 ≤ e.weighted n v :=
  mul_nonneg (le_max_right _ _) (e.nn _ _)

lemma weighted_bound {C : ℝ} (hC : 0 < C) (n : ℕ) (hf : ∀ x, e.f n x ≤ C*exp (e.u*x))
    (x : ℝ) :
    GridSum x (e.weighted n) ∧
    grid x (e.weighted n) ≤ 2/e.u * (C * exp (e.u*e.top n)) * geom (e.u/2) := by
  have hu := e.hu
  have H (v : ℝ) (hv : v < e.top n) :
      e.weighted n v ≤ 2/e.u * (C * exp (e.u*e.top n)) * exp (-(e.u/2)*(e.top n-v)) := by
    rw [weighted,weight,max_eq_left (sub_pos.mpr hv).le]
    have hp : e.top n - v ≤ 2/e.u * exp (e.u/2 * (e.top n - v)) := by
      have h := Real.add_one_le_exp (e.u/2*(e.top n-v))
      have ht : e.u/2*(e.top n-v) ≤ exp (e.u/2*(e.top n-v)) := by linarith only [h]
      rw [div_mul_eq_mul_div,le_div_iff₀ hu]
      linarith only [ht]
    apply (mul_le_mul hp (hf v) (e.nn _ _) (by positivity)).trans_eq
    calc
      _ = 2/e.u * C * exp (e.u/2*(e.top n-v)+e.u*v) := by rw [exp_add];ring
      _ = _ := by
        rw [show e.u/2*(e.top n-v)+e.u*v = e.u*e.top n+ -(e.u/2)*(e.top n-v) by ring,
          exp_add]
        ring
  have Hz (v : ℝ) (hv : e.top n ≤ v) : e.weighted n v ≤ 0*exp (-e.w*(v-e.top n)) := by
    rw [weighted,weight,max_eq_right (sub_nonpos.mpr hv),zero_mul,zero_mul]
  simpa only [zero_mul,zero_add] using grid_geom (e.weighted_nn n) e.hw (half_pos hu)
    (le_refl 0) (by positivity) Hz H x

lemma weighted_sum (n : ℕ) (x : ℝ) : GridSum x (e.weighted n) := by
  obtain ⟨_,hB,hf⟩ := e.left n
  exact (e.weighted_bound hB n hf x).1

def start := 2/e.u * geom (e.u/2) + e.c * (geom e.w + geom e.u)

lemma start_bound (x : ℝ) : e.moment 0 x ≤ e.start := by
  have h1 := (e.weighted_bound one_pos 0 (fun v => by simpa using e.initial v) x).2
  have h2 := (grid_geom (z := 0) (e.nn 0) e.hw e.hu zero_le_one zero_le_one
    (fun v _ => by simpa using e.right 0 v) (fun v _ => by simpa using e.initial v) x).2
  simpa [moment,start,mass] using add_le_add h1 (mul_le_mul_of_nonneg_left h2 e.cp.le)

lemma start_pos : 0 < e.start := by
  have := e.hu
  exact add_pos (mul_pos (by positivity) (geom_pos (half_pos e.hu)))
    (mul_pos e.cp (add_pos (geom_pos e.hw) (geom_pos e.hu)))

end Evolution

end
end Energy.Front

/-! The cost of moving the boundary and crossing it in one step. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

namespace Evolution
variable (e : Evolution)

lemma weight_right (n : ℕ) (v : ℝ) :
    e.weight (n+1) (v+1) * e.f (n+1) v ≤
      e.weighted (n+1) v - e.f (n+1) v + rightTail e.w (e.top (n+1)-1) v := by
  rw [weighted,weight,weight,rightTail]
  split
  next h =>
    rw [max_eq_right (by linarith)]
    have hp := mul_nonneg (le_max_right (e.top (n+1) - v) (0:ℝ)) (e.nn (n+1) v)
    linarith only [hp,e.right (n+1) v]
  next h =>
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    exact le_of_eq (by ring)

lemma weight_left (n : ℕ) (v : ℝ) :
    e.weight (n+1) v * e.f n (v+e.c) ≤ e.weighted n (v+e.c) +
      (e.c+(e.top (n+1)-e.top n))*e.f n (v+e.c) := by
  have h : e.weight (n+1) v ≤ e.weight n (v+e.c)+(e.c+(e.top (n+1)-e.top n)) := by
    rw [weight,weight]
    refine max_le ?_ ?_
    · linarith [le_max_left (e.top n - (v+e.c)) (0:ℝ)]
    linarith [le_max_right (e.top n - (v+e.c)) (0:ℝ),e.cp,e.top_mono n]
  rw [weighted,← add_mul]
  exact mul_le_mul_of_nonneg_right h (e.nn _ _)

def leakage := e.c * (exp e.w * geom e.w)

lemma leakage_pos : 0 < e.leakage := mul_pos e.cp (mul_pos (exp_pos _) (geom_pos e.hw))

/-- The term c times the mass in the definition of moment cancels
the displacement of the jump. The tail estimate covers all points
at or above the boundary minus one, including those beyond it. -/
lemma moment_step (n : ℕ) (x : ℝ) :
    e.moment (n+1) x ≤ e.moment n (x+e.c) +
      (e.top (n+1)-e.top n)*e.mass n (x+e.c) + e.leakage/rad (n+1)^3 := by
  have hw := e.weighted_sum (n+1) x
  have hb := e.mass_sum (n+1) x
  have hR := right_bound e.hw (e.top (n+1)-1) x
  have hy := ((hw.sub hb).add hR.1)
  have hz := ((e.weighted_sum n (x+e.c)).add
    ((e.mass_sum n (x+e.c)).mul (e.c+(e.top (n+1)-e.top n))))
  have hh := grid_mono hw ((hy.back.mul e.a).add (hz.shift.mul (1-e.a))) (fun v => by
    have hu := mul_le_mul_of_nonneg_left (e.step n v) (show 0 ≤ e.weight (n+1) v
      from le_max_right _ _)
    have ht := e.weight_right n (v-1)
    rw [sub_add_cancel] at ht
    change e.weight (n+1) v * e.f (n+1) v ≤ _
    linarith only [hu, mul_le_mul_of_nonneg_left ht e.ap.le,
      mul_le_mul_of_nonneg_left (e.weight_left n v) e.aq.le])
  rw [grid_add (hy.back.mul e.a) (hz.shift.mul (1-e.a)),grid_mul,
    grid_back x (fun v => e.weighted (n+1) v - e.f (n+1) v +
      rightTail e.w (e.top (n+1)-1) v),grid_add (hw.sub hb) hR.1,grid_sub hw hb,grid_mul,
    grid_shift x e.c (fun v => e.weighted n v + (e.c+(e.top (n+1)-e.top n))*e.f n v),
    grid_add (e.weighted_sum n (x+e.c))
      ((e.mass_sum n (x+e.c)).mul (e.c+(e.top (n+1)-e.top n))),grid_mul] at hh
  have ht : e.a * grid x (rightTail e.w (e.top (n+1)-1)) ≤
      (1-e.a) * (e.leakage/rad (n+1)^3) := by
    apply (mul_le_mul_of_nonneg_left hR.2 e.ap.le).trans_eq
    rw [show -e.w*(e.top (n+1)-1) = -e.w*e.top (n+1) + e.w by ring,
      exp_add,e.top_exp,leakage,← mul_div_assoc,← mul_assoc (1-e.a),e.center]
    ring
  apply le_of_mul_le_mul_left _ e.aq
  unfold moment mass
  linarith only [hh,ht,congrArg (· * grid x (e.f (n+1))) e.center]

end Evolution

end
end Energy.Front

/-! Splitting a lattice into a center segment and its two tails. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

namespace Evolution
variable (e : Evolution)

lemma mass_split {n : ℕ} {A R : ℝ} (h : ∀ v, e.f n v ≤ A) (hR : 0 < R) (x : ℝ) :
    e.mass n x ≤ e.moment n x/R + (R+1)*A + geom e.w / rad n^3 := by
  have hA := (e.nn _ _).trans (h 0)
  have hb := band_bound hR.le (e.top n) x
  have hw := e.weighted_sum n x
  have ht := right_bound e.hw (e.top n) x
  have hd := grid_mono (e.mass_sum n x) (((hw.mul (1/R)).add (hb.1.mul A)).add ht.1) (fun v => by
    have h1 := mul_nonneg (show 0 ≤ 1/R by positivity) (e.weighted_nn n v)
    unfold rightTail band
    split
    next hh =>
      rw [mul_one]
      split <;> linarith [h v,exp_pos (-e.w*v)]
    next hh =>
      rw [mul_zero,add_zero]
      split
      · linarith only [h1,e.right n v]
      next hv =>
        have hu : R ≤ e.weight n v :=
          le_trans (by by_contra! hlt;exact hh ⟨by linarith,by linarith⟩) (le_max_left _ _)
        rw [weighted,div_mul_eq_mul_div,add_zero,one_mul,le_div_iff₀ hR,mul_comm]
        exact mul_le_mul_of_nonneg_right hu (e.nn _ _))
  rw [grid_add ((hw.mul (1/R)).add (hb.1.mul A)) ht.1,grid_add (hw.mul (1/R)) (hb.1.mul A),
      grid_mul,grid_mul] at hd
  apply hd.trans
  apply add_le_add
  · rw [mul_comm (R+1),div_mul_eq_mul_div,one_mul]
    exact add_le_add (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg e.cp.le (e.mass_pos _ _))) hR.le)
      (mul_le_mul_of_nonneg_left hb.2 hA)
  simpa only [e.top_exp,div_mul_eq_mul_div,one_mul] using ht.2

end Evolution

end
end Energy.Front
