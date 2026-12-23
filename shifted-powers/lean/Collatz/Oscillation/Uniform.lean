module

public import Collatz.Oscillation.Density

@[expose] public section

namespace Collatz.Oscillation

open Filter Topology Finset Classical Real
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal

noncomputable section

variable {a b x y : ℝ} {m n : ℕ}

/-- The index i refers to the positive observation time i+1. -/
def avg (f : ℕ → ℝ) (N : ℕ) := (∑ i ∈ range N, f i) / N

lemma avg_add (f g : ℕ → ℝ) (N : ℕ) :
    avg (fun i => f i + g i) N = avg f N + avg g N := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

lemma avg_sub (f g : ℕ → ℝ) (N : ℕ) :
    avg (fun i => f i - g i) N = avg f N - avg g N := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

lemma avg_const (x : ℝ) {N : ℕ} (hN : 0 < N) :
    avg (fun _ => x) N = x := by
  simp only [avg,sum_const,card_range,nsmul_eq_mul]
  field_simp

lemma avg_mono (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i) (N : ℕ) : avg f N ≤ avg g N :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (by positivity)

theorem avg_shift {f : ℕ → ℝ} {A : ℝ} (hf : ∀ i, |f i| ≤ A) (k : ℕ) :
    Tendsto (fun N => avg (fun i => f (i+k)) N - avg f N) atTop (𝓝 0) := by
  refine small_of_abs (tendsto_const_div_atTop_nhds_zero_nat (2*k*A)) ?_
  filter_upwards with N
  have he : (∑ i ∈ range N, f (i+k)) - ∑ i ∈ range N, f i =
      (∑ i ∈ range k, f (i+N)) - ∑ i ∈ range k, f i := by
    have hl := sum_range_add f k N
    have hr := sum_range_add f N k
    rw [add_comm N] at hr
    simp only [Nat.add_comm] at hl hr ⊢
    linarith
  have hb (l : ℕ) : |∑ i ∈ range k, f (i+l)| ≤ k*A := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum fun _ _ => hf _).trans_eq (by simp)
  rw [avg,avg,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (by linarith [hb N,show |∑ i ∈ range k, f i| ≤ k*A by simpa using hb 0])

def below (x : ℝ) (i : ℕ) := if tau i < x then (1:ℝ) else 0

lemma below_bound (x : ℝ) (i : ℕ) : |below x i| ≤ 1 := by unfold below; split <;> simp

lemma mean_turn (k : ℕ) : Tendsto (avg (below (tau k))) atTop (𝓝 (tau k)) := by
  have ht := avg_shift (f := tau) (A := 1) (fun n =>
    by rw [abs_of_pos (tau_mem n).1]; exact (tau_mem n).2.le) (k+1)
  have hc := avg_shift (below_bound (tau k)) (k+1)
  have he := (ht.add hc).const_sub (tau k)
  rw [add_zero,sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h (i : ℕ) : below (tau k) (i+(k+1)) = tau i + tau k - tau (i+(k+1)) := by
    rw [← Nat.add_assoc]; exact turn_indicator i k
  simp only [h,avg_sub,avg_add,avg_const _ hN]
  ring

lemma below_mono (h : x ≤ y) (i : ℕ) : below x i ≤ below y i := by
  unfold below
  split_ifs <;> norm_num; linarith

theorem uniform (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Tendsto (avg (below x)) atTop (𝓝 x) := by
  by_cases h₀ : x = 0
  · subst x
    have h : below 0 = fun _ => 0 :=
      funext fun i => ite_eq_right (not_lt.mpr (tau_mem i).1.le)
    rw [h]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ h => (avg_const _ h).symm)
  by_cases h₁ : x = 1
  · subst x
    have h : below 1 = fun _ => 1 := funext fun i => ite_eq_left (tau_mem i).2
    rw [h]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ h => (avg_const _ h).symm)
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨k,hk,hl⟩ := tau_dense (le_max_left 0 a) hx' (max_lt (lt_of_le_of_ne hx (Ne.symm h₀)) ha)
    filter_upwards [(mean_turn k).eventually (Ioi_mem_nhds ((le_max_right _ _).trans_lt hk))] with N hN
    exact lt_of_lt_of_le hN (avg_mono _ _ (below_mono hl.le) _)
  intro b hb
  obtain ⟨k,hk,hl⟩ := tau_dense hx (min_le_left 1 b) (lt_min (lt_of_le_of_ne hx' h₁) hb)
  filter_upwards [(mean_turn k).eventually (Iio_mem_nhds (hl.trans_le (min_le_right _ _)))] with N hN
  exact lt_of_le_of_lt (avg_mono _ _ (below_mono hk.le) _) hN

theorem uniform_Ico (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    Tendsto (avg (fun i => if tau i ∈ Set.Ico a b then (1:ℝ) else 0)) atTop (𝓝 (b-a)) := by
  have he (i : ℕ) : (if tau i ∈ Set.Ico a b then (1:ℝ) else 0) = below b i - below a i := by
    simp only [below,Set.mem_Ico]
    grind
  simp_rw [he]
  exact ((uniform (ha.trans hab) hb).sub (uniform ha (hab.trans hb))).congr
    (fun N => (avg_sub _ _ N).symm)

lemma frequent_turns (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ᶠ i in atTop, tau i ∈ Set.Ioo a b := by
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  let f := fun i => if tau i ∈ Set.Ico c b then (1:ℝ) else 0
  intro h
  have he : ∀ᶠ i in atTop, f i = 0 :=
    h.mono fun i hi => ite_eq_right fun hx => hi ⟨hc.trans_le hx.1,hx.2⟩
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  have hf : ∀ i, |f i| ≤ 1 := by intro i; unfold f; split <;> simp
  have h₁ := (avg_shift hf k).add (uniform_Ico (ha.trans hc.le) hb hc'.le)
  rw [zero_add] at h₁
  have h₂ : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (b-c)) := by
    apply h₁.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    change avg (fun i => f (i+k)) N - avg f N + avg f N = _
    rw [sub_add_cancel,show (fun i => f (i+k)) = fun _ => 0 from funext fun _ =>
      hk _ (by omega),avg_const _ hN]
  exact (sub_pos.mpr hc').ne' (tendsto_nhds_unique h₂ tendsto_const_nhds)

end

end Collatz.Oscillation
