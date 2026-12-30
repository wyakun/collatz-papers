module

public import Energy.Front.Evolution

@[expose] public section

/-! Control of the squared lattice differences by the drop in the square sum. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

namespace Evolution
variable (e : Evolution)

def mass (n : ℕ) (x : ℝ) := grid x (e.f n)
def square (n : ℕ) (x : ℝ) := grid x (fun v => e.f n v ^ 2)
def diff (n : ℕ) (x : ℝ) := grid x (fun v => (e.f n v - e.f n (v-1))^2)

lemma mass_pos (n : ℕ) (x : ℝ) : 0 ≤ e.mass n x := grid_nn x (e.nn n)
lemma square_pos (n : ℕ) (x : ℝ) : 0 ≤ e.square n x := grid_nn _ fun _ => sq_nonneg _
lemma diff_pos (n : ℕ) (x : ℝ) : 0 ≤ e.diff n x := grid_nn _ fun _ => sq_nonneg _

lemma square_sum (n : ℕ) (x : ℝ) : GridSum x (fun v => e.f n v ^ 2) := by
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (e.mass_sum n x)
  intro i
  exact pow_le_of_le_one (e.nn _ _) (e.bound _ _) (by decide)

lemma square_bound {n : ℕ} {A : ℝ} (h : ∀ x, e.f n x ≤ A) (x : ℝ) :
    e.square n x ≤ A * e.mass n x := by
  rw [square,mass,← grid_mul]
  exact grid_mono (e.square_sum n x) ((e.mass_sum n x).mul A) fun v => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h v) (e.nn _ _)

lemma diff_sum (n : ℕ) (x : ℝ) : GridSum x (fun v => (e.f n v-e.f n (v-1))^2) := by
  have h := e.square_sum n x
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (h.add h.back)
  dsimp only
  nlinarith only [mul_nonneg (e.nn n (x+i)) (e.nn n (x+i-1))]

lemma diff_step (n : ℕ) (x : ℝ) :
    e.square (n+1) x + e.diff (n+1) x / 4 ≤ e.square n (x+e.c) := by
  have h := e.square_sum (n+1) x
  have hs : GridSum x (fun v => e.f n (v+e.c)^2) := (e.square_sum n (x+e.c)).shift
  have hk := grid_mono (((h.sub (h.back.mul e.a)).mul (1-e.a)).add
    ((e.diff_sum (n+1) x).mul e.a)) (hs.mul ((1-e.a)^2))
    (fun v => by
      have hm := e.mono n v
      have hh := e.step n v
      have hb : (e.f (n+1) v - e.a * e.f (n+1) (v-1))^2 ≤
          ((1-e.a)*e.f n (v+e.c))^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hm) (by linarith only [hh]) 2
      linarith only [hb])
  rw [grid_add ((h.sub (h.back.mul e.a)).mul (1-e.a)) ((e.diff_sum (n+1) x).mul e.a),
    grid_mul,grid_sub h (h.back.mul e.a),grid_mul,grid_back x (fun v => e.f (n+1) v^2),grid_mul,grid_mul,
    grid_shift x e.c (fun v => e.f n v^2)] at hk
  change (1-e.a)*(e.square (n+1) x-e.a*e.square (n+1) x) + e.a * e.diff (n+1) x ≤
    (1-e.a)^2 * e.square n (x+e.c) at hk
  have hb : (1-e.a)^2/4 ≤ e.a := by nlinarith [e.a_lo,e.a_hi]
  apply le_of_mul_le_mul_left _ (pow_pos e.aq 2)
  linarith only [hk,mul_le_mul_of_nonneg_right hb (e.diff_pos (n+1) x)]

end Evolution

end
end Energy.Front

/-! From lattice differences to a pointwise estimate. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

namespace Evolution
variable (e : Evolution)

lemma sobolev (n : ℕ) (x : ℝ) (i : ℤ) :
    e.f n (x+i)^4 ≤ 4 * e.square n x * e.diff n x := by
  let g (k : ℕ) := i-(k:ℤ)
  have hi : Function.Injective g := by intro j k h;unfold g at h;omega
  let t (k : ℕ) := e.f n (x+g k)
  have ht (k : ℕ) : t (k+1) = e.f n (x+g k-1) := by
    unfold t g
    push_cast
    congr 1
    ring
  have hlim : Tendsto t atTop (𝓝 0) := (Summable.comp_injective (e.mass_sum n x) hi).tendsto_atTop_zero
  have hl := ((hlim.pow 2).const_sub (t 0 ^ 2)).pow 2
  rw [show (0:ℝ)^2 = 0 by norm_num,sub_zero,← pow_mul] at hl
  have h0 : t 0 = e.f n (x+i) := by simp [t,g]
  rw [← h0]
  refine le_of_tendsto' hl (fun m => ?_)
  have ha := e.square_sum n x
  have hb := ha.back
  have sm := (ha.add hb).mul 2
  have hc : (∑ k ∈ range m, (t k + t (k+1))^2) ≤ 4*e.square n x := by
    have hm := Summable.sum_le_tsum ((range m).image g) (fun _ _ => by dsimp;positivity) sm
    rw [sum_image hi.injOn] at hm
    change _ ≤ grid x (fun v => 2*(e.f n v ^ 2 + e.f n (v-1)^2)) at hm
    rw [grid_mul,grid_add ha hb,grid_back x (fun v => e.f n v ^ 2)] at hm
    rw [square]
    refine le_trans (b := ∑ k ∈ range m, 2*(e.f n (x+g k)^2 + e.f n (x+(g k:ℝ)-1)^2))
      (sum_le_sum ?_) (by linarith only [hm])
    intro k _
    rw [ht]
    unfold t
    nlinarith only [sq_nonneg (e.f n (x+g k)-e.f n (x+g k-1))]
  have hd : (∑ k ∈ range m, (t k - t (k+1))^2) ≤ e.diff n x := by
    have hm := Summable.sum_le_tsum ((range m).image g) (fun _ _ => sq_nonneg _) (e.diff_sum n x)
    rw [sum_image hi.injOn] at hm
    simp_rw [ht]
    exact hm
  have he : ∑ k ∈ range m, (t k + t (k+1))*(t k - t (k+1)) = t 0^2 - t m^2 := by
    rw [← sum_range_sub' (fun k => t k^2) m]
    exact sum_congr rfl fun _ _ => by ring
  rw [← he]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hc hd (sum_nonneg (fun _ _ => sq_nonneg _))
      (mul_nonneg (by norm_num) (e.square_pos _ _)))

end Evolution

end
end Energy.Front

/-! Iterating the decrease of the square sum. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

namespace Evolution
variable (e : Evolution)

lemma fourth_step (n : ℕ) (x : ℝ) (i : ℤ) :
    e.f (n+1) (x+i)^4 ≤ 16 * (e.square n (x+e.c)^2 - e.square (n+1) x^2) := by
  have hd := e.diff_step n x
  have hu : e.square (n+1) x + e.diff (n+1) x / 4 ≥ 0 :=
    add_nonneg (e.square_pos _ _) (div_nonneg (e.diff_pos _ _) (by norm_num))
  linarith only [e.sobolev (n+1) x i, pow_le_pow_left₀ hu hd 2,
    sq_nonneg (e.diff (n+1) x), mul_nonneg (e.square_pos (n+1) x) (e.diff_pos (n+1) x)]

lemma fourth (k m : ℕ) (x : ℝ) (i : ℤ) :
    (m:ℝ) * e.f (k+m) (x+i)^4 ≤
      16 * (e.square k (x+m*e.c)^2 - e.square (k+m) x ^ 2) := by
  induction m generalizing x i with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,
      show x+(m*e.c+e.c) = x+e.c+m*e.c by ring]
    obtain ⟨j,hj⟩ := e.predecessor (k+m) x i
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (e.nn _ _) hj 4) (Nat.cast_nonneg m)
    linarith only [ht,ih (x+e.c) j,e.fourth_step (k+m) x i]

theorem point_of_square {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    ((n:ℝ)-k)*e.f n x^4 ≤ 16 * e.square k (x+(n-k:ℕ)*e.c)^2 := by
  have h := e.fourth k (n-k) x 0
  rw [Nat.add_sub_of_le hk,Int.cast_zero,add_zero,Nat.cast_sub hk] at h
  rw [Nat.cast_sub hk]
  linarith only [h,sq_nonneg (e.square n x)]

end Evolution

end
end Energy.Front
