module

public import Weights.Arrival

/-! Estimates for polynomial and geometric sums used in counting labels. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Bridge (decay decay_pos)
variable {m n : ℕ} {s : ℝ}

lemma global_bound {f g : ℕ → ℝ} (hg : ∀ n, 0 < g n) {C : ℝ} (hc : 0 < C)
    (h : ∀ᶠ n in atTop, f n ≤ C * g n) : ∃ B : ℝ, 0 < B ∧ ∀ n, f n ≤ B * g n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨m,_,hm⟩ := exists_max_image (range (N+1)) (fun n => f n / g n)
    (nonempty_range_iff.mpr (by omega))
  refine ⟨max C (f m/g m),hc.trans_le (le_max_left _ _),?_⟩
  intro n
  rcases le_or_gt N n with hn|hn
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg _).le)
  exact (div_le_iff₀ (hg _)).mp ((hm n (mem_range.mpr (by omega))).trans (le_max_right _ _))

lemma Law.inv_bound (h : Law s (orderAt s)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, inverse s n ≤ B * orderAt s n := by
  obtain ⟨_,_,C,_,_,hC,hh⟩ := h
  exact global_bound (orderAt_pos _) hC (hh.mono fun _ e => e.2.2.2)

lemma Law.at_entropy (cert : Grid.Certificate) : Law theta (orderAt theta) := by
  obtain ⟨_,he,_,h⟩ := left_law cert
  exact h theta (by linarith) (by rw [critical_eq]; linarith [p_bias.1])

lemma theta_bound (cert : Grid.Certificate) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, inverse theta n ≤ C * decay n := by
  obtain ⟨C,hC,h⟩ := (Law.at_entropy cert).inv_bound
  exact ⟨C,hC,fun n => by simpa only [order_theta] using h n⟩

lemma rt_ratio (h : m+1 ≤ 4*(n+1)) : rt m ≤ 2*rt n := by
  have hh : rt m ^ 2 ≤ (2*rt n)^2 := by
    rw [rt_sq,mul_pow,rt_sq]
    have ht : (m:ℝ)+1 ≤ 4*(n+1:ℝ) := by exact_mod_cast h
    linarith
  nlinarith only [hh,rt_pos m,rt_pos n]

lemma gap_decay (n : ℕ) : decay n ≤ 6*((rt n)⁻¹-(rt (n+1))⁻¹) := by
  have h := rt_ratio (m := n+1) (n := n) (by omega)
  have hp := rt_pos n
  have hq := rt_pos (n+1)
  have he : (rt n)⁻¹-(rt (n+1))⁻¹ =
      1/(rt n * rt (n+1) * (rt n+rt (n+1))) := by
    field_simp
    nlinarith [rt_sq n,rt_sq (n+1),Nat.cast_succ (R := ℝ) n]
  rw [he,Bridge.decay,← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left h hp.le)
    (show rt n + rt (n+1) ≤ 3*rt n by linarith) (by positivity) (by positivity)
  linarith only [hu]

lemma range_tail (s : Finset ℕ) (n : ℕ) (h : ∀ i ∈ s, n ≤ i) :
    ∑ i ∈ s, decay i ≤ 6*(rt n)⁻¹ := by
  let m := n + s.sup id + 1
  have ht : s ⊆ Ico n m := by
    intro i hi
    have hu : i ≤ s.sup id := le_sup (f := id) hi
    exact mem_Ico.mpr ⟨h i hi,by unfold m; omega⟩
  apply (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => (decay_pos i).le)).trans
  apply (sum_le_sum fun i _ => gap_decay i).trans
  rw [← mul_sum,sum_Ico_eq_sub _ (by unfold m; omega : n ≤ m),
    sum_range_sub' (fun i => (rt i)⁻¹),sum_range_sub' (fun i => (rt i)⁻¹)]
  linarith only [inv_pos.mpr (rt_pos m)]

lemma geometric_absorb {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, rt n ^ 3 * exp (-a*n) ≤ B := by
  let b := a/3
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(2+1/b)^3,by positivity,?_⟩
  intro n
  have hl : rt n ≤ (n:ℝ)+2 := by nlinarith [rt_sq n,rt_pos n]
  have ht := pow_le_pow_left₀ (rt_pos n).le (hl.trans (exp_linear hb (by positivity))) 3
  rw [mul_pow,← exp_nat_mul] at ht
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  convert ht using 3
  unfold b
  push_cast
  ring

lemma decay_discount {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ n N : ℕ, decay n * exp (-a*|(N:ℝ)-n|) ≤
      B*decay N*exp (-(a/2)*|(N:ℝ)-n|) := by
  obtain ⟨B,hB,h⟩ := geometric_absorb (by positivity : 0 < a/2)
  refine ⟨max 1 B,one_pos.trans_le (le_max_left _ _),?_⟩
  intro n N
  rw [show -a*|(N:ℝ)-n| = -(a/2)*|(N:ℝ)-n| + -(a/2)*|(N:ℝ)-n| by ring,
    exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rcases le_or_gt N n with he|he
  · have hl := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : -(a/2) ≤ 0) (abs_nonneg ((N:ℝ)-n)))
    exact ((mul_le_of_le_one_right (decay_pos _).le hl).trans (decay_antitone he)).trans
      (le_mul_of_one_le_left (decay_pos _).le (le_max_left _ _))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le he.le
  rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_right (shift_back n j) (exp_pos _).le).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((h j).trans (le_max_right _ _)) (decay_pos _).le

end
end Collatz.Weights
