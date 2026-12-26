module

public import Records.Stopping

/-! A uniform strict loss for the actual killed transition kernel, with a polynomial bound on each coefficient. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
open Collatz.Bridge (decay decay_pos)
variable {a h L R : ℝ} {n r : ℕ}

def bank (R : ℝ) := 1 + inputCost R * totalDecay
def reserve (r : ℕ) := 2*bank (r*slope)/kill r
def gamma (r : ℕ) := 1-kill r/8

lemma barrier_nn (r : ℕ) : 0 ≤ (r:ℝ)*slope :=
  mul_nonneg (Nat.cast_nonneg _) slope_bias.1.le

lemma bank_ge (hR : 0 ≤ R) : 1 ≤ bank R :=
  le_add_of_nonneg_right (mul_pos (inputCost_pos hR) total_pos).le

lemma reserve_ge (r : ℕ) : 1 ≤ reserve r := by
  rw [reserve,le_div_iff₀ (kill_bias r).1]
  linarith [(kill_bias r).2,bank_ge (barrier_nn r)]

lemma gamma_bias (r : ℕ) : Bias (gamma r) := by
  unfold gamma
  constructor <;> linarith [(kill_bias r).1,(kill_bias r).2]

lemma damp_le (hr : 2 ≤ r) : damp (r*slope) ≤ 1/4 := by
  have hl : 0 < log 3 := log_pos (by norm_num)
  have he : log 3 * -((r:ℝ)*slope) = -((r:ℝ)*log 2) := by unfold Rates.slope; field_simp
  rw [damp,he,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) hr)

theorem choose_reset (ha : 0 < a) :
    ∃ r : ℕ, 2 ≤ r ∧ 4*bank (r*slope)/2^(r+1) < a := by
  have hs : Summable (fun r : ℕ => 4*bank (r*slope)/2^(r+1)) := by
    have hl : ‖(1:ℝ)/2‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (by norm_num)]; norm_num
    have hu := summable_pow_mul_geometric_of_norm_lt_one 1 hl
    have hv := summable_geometric_of_norm_lt_one hl
    let D := 32*constantB^2*visits*totalDecay^2
    apply ((hu.mul_left (2*D*slope)).add (hv.mul_left (2*(1+D)))).congr
    intro r
    simp only [D,bank,inputCost,one_div,inv_pow,pow_succ,pow_zero]
    ring
  exact ((eventually_ge_atTop 2).and (hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds ha))).exists

def toll (R a L h : ℝ) (j : ℕ) :=
  E slope fun w : Bits j => if crossing R a h w then L + flow h w j else 0

lemma toll_nn (hh : 0 ≤ h) (hl : 0 ≤ L) (j : ℕ) : 0 ≤ toll R a L h j := by
  unfold toll
  apply (E_const (n := j) slope 0).ge.trans
  apply E_mono slope_bias
  intro w
  split
  · exact add_nonneg hl (flow_nn hh _ _)
  exact le_rfl

lemma toll_le (hR : 0 ≤ R) (hh : 0 ≤ h) (a L : ℝ) (j : ℕ) :
    toll R a L h j ≤ L * prob slope (crossing R a h (n := j)) +
      (damp R * h * prob slope (dropAt R (n := j)) + inputCost R * decay j) := by
  apply le_trans _ (add_le_add le_rfl (first_moment hR hh j))
  rw [toll,prob,← E_mul,← E_add]
  apply E_mono slope_bias
  intro w
  by_cases hx : crossing R a h w
  · simp [hx,hx.1]
  simp only [ite_eq_right hx,mul_zero,zero_add]
  split
  · exact flow_nn hh _ _
  exact le_rfl

lemma toll_sum (hR : 0 ≤ R) (hh : 0 ≤ h) (a L : ℝ) (N : ℕ) :
    ∑ j ∈ range (N+1), toll R a L h j ≤
      L * ∑ j ∈ range (N+1), prob slope (crossing R a h (n := j)) +
      (damp R*h + bank R) := by
  apply (sum_le_sum (fun j _ => toll_le hR hh a L j)).trans
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have hd : 0 ≤ damp R*h := mul_nonneg (exp_pos _).le hh
  apply add_le_add le_rfl
  apply add_le_add (mul_le_of_le_one_right hd (total_stops R N))
  exact (mul_le_mul_of_nonneg_left (decay_range _) (inputCost_pos hR).le).trans
    (le_add_of_nonneg_left one_pos.le)

theorem contract (hr : 2 ≤ r) (ha : 4*bank (r*slope)/2^(r+1) < a)
    (hh : 0 ≤ h) (N : ℕ) :
    ∑ j ∈ range (N+1), toll (r*slope) a (reserve r) h j ≤
      gamma r * (reserve r + h) := by
  let R := (r:ℝ)*slope
  have hR := barrier_nn r
  have hl : 0 ≤ reserve r := zero_le_one.trans (reserve_ge r)
  have hq := kill_bias r
  have he : reserve r * kill r = 2*bank R := div_mul_cancel₀ _ hq.1.ne'
  have hb := bank_ge hR
  have hu := mul_le_mul_of_nonneg_right (damp_le hr) hh
  have hv := mul_le_mul_of_nonneg_right hq.2.le hh
  apply (toll_sum hR hh a (reserve r) N).trans
  unfold gamma
  by_cases hs : h ≤ 4*bank (r*slope)
  · have hf := lt_of_le_of_lt (div_le_div_of_nonneg_right hs (by positivity : (0:ℝ) ≤ 2^(r+1))) ha
    have ht := mul_le_mul_of_nonneg_left (killed hf N) hl
    unfold R at he
    linarith only [ht,he,hu,hv,hb,hh]
  have hm : ∑ j ∈ range (N+1), prob slope (crossing (r*slope) a h (n := j)) ≤ 1 :=
    (sum_le_sum (fun _ _ => prob_mono slope_bias (fun _ h => h.1))).trans
      (total_stops (r*slope) N)
  unfold R at he
  linarith only [mul_le_of_le_one_right hl hm,he,hu,hv,hs,hb]

theorem toll_decay (hr : 2 ≤ r) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → ∀ j,
     toll (r*slope) a (reserve r) h j ≤ C * decay j * (reserve r + h) := by
  have hR := barrier_nn r
  let R := r*slope
  let D := constantB*(R+1+1)*(0+2)
  have hd : 0 < D := by have := constantB_pos; unfold D R; positivity
  have hi := inputCost_pos hR
  refine ⟨D + inputCost (r*slope),by positivity,?_⟩
  intro h hh j
  have hp := prob_nonneg slope_bias (dropAt (r*slope) (n := j))
  have h₀ : 0 ≤ reserve r := zero_le_one.trans (reserve_ge r)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hh ((damp_le hr).trans (by norm_num))) hp
  have hu : prob slope (crossing (r*slope) a h (n := j)) ≤
      prob slope (dropAt (r*slope) (n := j)) := prob_mono slope_bias (fun _ h => h.1)
  have hb : prob slope (dropAt (r*slope) (n := j)) ≤ D*decay j := drop_cost hR j
  have hs := le_mul_of_one_le_right (mul_pos hi (decay_pos j)).le
    ((reserve_ge r).trans (le_add_of_nonneg_right hh))
  linarith only [toll_le hR hh a (reserve r) j,hm,hs,
    mul_le_mul_of_nonneg_left (hu.trans hb) h₀,mul_le_mul_of_nonneg_left hb hh]

end
end Collatz.B2
