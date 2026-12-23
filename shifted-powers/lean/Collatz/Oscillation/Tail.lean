module

public import Collatz.Oscillation.Covers

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {ε l r : ℝ} {s : Finset ℕ}

lemma all_bounds {f g : ℕ → ℝ} (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (ho : SameOrder f g) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ i, l*g i ≤ f i ∧ f i ≤ u*g i := by
  have hs : ∃ N : ℕ, ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
      ∀ i ≥ N, l*g i ≤ f i ∧ f i ≤ u*g i := by
    obtain ⟨l,u,hl,hu,h⟩ := ho
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    exact ⟨N,l,u,hl,hu,fun i hi => (hN i hi).2⟩
  suffices h : Nat.find hs = 0 by
    obtain ⟨l,u,hl,hu,hb⟩ := Nat.find_spec hs
    exact ⟨l,u,hl,hu,fun i => hb i (by omega)⟩
  by_contra he
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero he
  have h := Nat.find_spec hs
  rw [hN] at h
  obtain ⟨l,u,hl,hu,hb⟩ := h
  have hp := div_pos (hf N) (hg N)
  apply (Nat.find_min hs (m := N) (by omega))
  refine ⟨min l (f N/g N),max u (f N/g N),lt_min hl hp,hu.trans_le (le_max_left _ _),?_⟩
  intro i hi
  rcases hi.eq_or_lt with rfl|h'
  · exact ⟨(le_div_iff₀ (hg _)).mp (min_le_right _ _),(div_le_iff₀ (hg _)).mp
      (le_max_right _ _)⟩
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (hg i).le).trans (hb i h').1,
    (hb i h').2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg i).le)⟩

def model (d i : ℕ) := exp (-((i:ℝ)+1)*(rate 2-rate d))*decay i

lemma jump_bounds (hd : 2 ≤ d) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ i, l*model d i ≤ jumps d i ∧ jumps d i ≤ u*model d i := by
  apply all_bounds (g := model d) (jumps_pos hd) (fun i => mul_pos (exp_pos _) (decay_pos _))
  obtain ⟨l,u,hl,hu,h⟩ := jump_asymptotic hd
  refine ⟨l,u,hl,hu,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with i hi
  have he : model d i = exp (-((i:ℝ)+1)*(rate 2-rate d)) / (((i:ℝ)+1)*√((i:ℝ)+1)) := by
    rw [model,decay,rt,pow_succ,sq_sqrt (by positivity),← mul_div_assoc,mul_one]
  simpa only [jumps,he,Nat.cast_add,Nat.cast_one] using hi

lemma decay_le (i : ℕ) : decay i ≤ 1 := by
  have hp : 1 ≤ rt i := by simp [rt]
  exact one_div_le_one_div_of_le one_pos (one_le_pow₀ hp) |>.trans_eq (by simp)

lemma square_jump_bounds :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ i, l*decay i ≤ jumps 2 i ∧ jumps 2 i ≤ u*decay i := by
  simpa [model] using jump_bounds (d := 2) le_rfl

lemma decay_step (i : ℕ) : decay i ≤ 6 / rt i - 6 / rt (i+1) := by
  let x := rt i
  let y := rt (i+1)
  have hx : 0 < x := rt_pos _
  have hy : 0 < y := rt_pos _
  have hy' : y^2 = x^2+1 := by rw [show y^2 = _ from rt_sq _,show x^2 = _ from rt_sq _]; push_cast; ring
  have hm : 1 ≤ x := by simp [x,rt]
  have hle : y ≤ 2*x := by nlinarith
  have ha : y*(y+x) ≤ 6*x^2 := by
    refine (mul_le_mul hle (show y+x ≤ 3*x by linarith) (by positivity) (by positivity)).trans_eq ?_
    ring
  have he : (y-x)*(y+x) = 1 := by nlinarith
  change 1/x^3 ≤ 6/x - 6/y
  rw [div_sub_div _ _ hx.ne' hy.ne',div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < y+x by positivity)
  calc
    _ = x*(y*(y+x)) := by ring
    _ ≤ x*(6*x^2) := mul_le_mul_of_nonneg_left ha hx.le
    _ = (6*y-x*6)*x^3*(y+x) := by linear_combination -6*x^3 * he

theorem decay_tail (M : ℕ) : ∑' i : ℕ, decay (i+M) ≤ 6 / rt M := by
  apply ((summable_nat_add_iff M).mpr decay_sum).tsum_le_of_sum_range_le
  intro n
  refine (sum_le_sum (fun i _ => decay_step (i+M))).trans ?_
  simp only [show ∀ i, i+M+1 = (i+1)+M from fun _ => by omega]
  rw [sum_range_sub' (fun i => 6 / rt (i+M)),zero_add]
  exact sub_le_self _ (div_nonneg (by norm_num) (rt_pos _).le)

lemma decay_lower (i : ℕ) : exp (-((i:ℝ)+1)*2) ≤ decay i := by
  have ht : rt i ≤ (i:ℝ)+1 := by
    rw [rt,sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [Nat.cast_nonneg (α := ℝ) i]⟩
  rw [decay,neg_mul,exp_neg,← one_div]
  apply one_div_le_one_div_of_le (pow_pos (rt_pos _) _)
  rw [pow_succ,rt_sq,mul_two,exp_add]
  have h : (i:ℝ)+1 ≤ exp ((i:ℝ)+1) := by linarith [add_one_le_exp ((i:ℝ)+1)]
  exact mul_le_mul h (ht.trans h) (rt_pos _).le (exp_pos _).le

lemma gap_positive (hd : 3 ≤ d) : 0 < rate 2 - rate d := by
  simpa only [delta,J_higher hd] using delta_pos (tilt_qd hd) (qd_lt_slope hd)

theorem exponential_bounds (hd : 3 ≤ d) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
    (∀ i : ℕ, l*exp (-((i:ℝ)+1)*(rate 2-rate d+2)) ≤ jumps d i) ∧
    (∀ M : ℕ, ∑' i, jumps d (i+M) ≤ u * exp (-(M:ℝ)*(rate 2-rate d))) := by
  let δ := rate 2 - rate d
  have hδ : 0 < δ := gap_positive hd
  have hd2 : 2 ≤ d := by omega
  obtain ⟨l,u,hl,hu,h⟩ := jump_bounds hd2
  have hz : Bias (exp (-δ)) := ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩
  refine ⟨l,u*(1-exp (-δ))⁻¹,hl,mul_pos hu (inv_pos.mpr hz.compl.1),?_,?_⟩
  · intro i
    refine le_trans ?_ (h i).1
    rw [model,mul_add,exp_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (decay_lower i) (exp_pos _).le) hl.le
  intro M
  have hs := ((summable_geometric_of_lt_one hz.1.le hz.2).mul_right
    (exp (-(M:ℝ)*δ))).mul_left u
  have he : u * (1-exp (-δ))⁻¹ * exp (-(M:ℝ)*δ) =
      ∑' i : ℕ, u * (exp (-δ)^i * exp (-(M:ℝ)*δ)) := by
    rw [tsum_mul_left,tsum_mul_right,tsum_geometric_of_lt_one hz.1.le hz.2,mul_assoc]
  refine le_trans (((summable_nat_add_iff M).mpr (jumps_sum hd2)).tsum_le_tsum ?_ hs) he.ge
  intro i
  refine (h (i+M)).2.trans (mul_le_mul_of_nonneg_left ?_ hu.le)
  rw [model,← exp_nat_mul,← exp_add]
  apply (mul_le_of_le_one_right (exp_pos _).le (decay_le _)).trans
  rw [exp_le_exp,Nat.cast_add]
  change -((i:ℝ)+M+1)*δ ≤ _
  linarith

end

end Collatz.Oscillation
