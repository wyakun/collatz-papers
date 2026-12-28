module

public import Weights.Compare
public import Weights.Moments
public import Records.BandMass

/-! The left-hand moment law, including the entropy exponent. The lower estimate is independent of the finite certificate. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Histories
open Bridge (decay decay_pos)
variable {n S : ℕ} {c s u ε : ℝ} {f : ℕ → ℝ}

def Law (s : ℝ) (f : ℕ → ℝ) :=
  ∃ u l C : ℝ, 0 < u ∧ 0 < l ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (l*f n ≤ Z s u n ∧ Z s u n ≤ Z s 0 n ∧ Z s 0 n ≤ C*f n) ∧
    (l*f n ≤ admitted s n ∧ admitted s n ≤ inverse s n ∧ inverse s n ≤ C*f n)

lemma price_nn (s : ℝ) (k : ℕ) : 0 ≤ price s ^ k := pow_nonneg (price_pos _).le _

lemma Z_mono (s : ℝ) (n : ℕ) (hc : c ≤ u) : Z s u n ≤ Z s c n := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => price_nn _ _)
  intro x hx
  exact mem_selected.mpr ⟨(mem_selected.mp hx).1,hc.trans (mem_selected.mp hx).2⟩

theorem law_of_estimates (hs : 0 < s) (hf : ∀ n, 0 ≤ f n) (hu : 0 < u)
    (lo : ∃ l : ℝ, 0 < l ∧ ∀ᶠ n in atTop, l*f n ≤ Z s u n)
    (hi : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Z s 0 n ≤ C*f n) : Law s f := by
  obtain ⟨l,hl,h⟩ := lo
  obtain ⟨C,hC,H⟩ := hi
  let d := (u/2)^s * price s / (1+price s)
  have hp := price_pos s
  have hd : 0 < d := by unfold d; positivity
  have hg := liftFactor_pos hs
  refine ⟨u,min l (d*l),max C (liftFactor s*C),hu,lt_min hl (by positivity),
    lt_of_lt_of_le hC (le_max_left _ _),?_⟩
  filter_upwards [h,H,eventually_ge_atTop 2] with n h₁ h₂ hn
  cases n with
  | zero => omega
  | succ n =>
    have h₃ := (mul_le_mul_of_nonneg_left h₁ hd.le).trans (admitted_lower (by omega) hs hu)
    have h₄ := (inverse_upper (by omega) hs (n := n)).trans (mul_le_mul_of_nonneg_left h₂ hg.le)
    rw [← mul_assoc] at h₃ h₄
    refine ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (hf _)).trans h₁,
      Z_mono _ _ hu.le,h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hf _))⟩,?_⟩
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (hf _)).trans h₃,admitted_upper hs _,
      h₄.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hf _))⟩

lemma weighted_slice (hn : 0 < n) (hc : 0 ≤ c) (S : ℕ) (s : ℝ) :
    Band.number n S c * price s ^ S ≤ Z s c n := by
  have h : (selected n c).filter (fun x => dur n x=S) ⊆ selected n c := filter_subset _ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h (f := fun x => price s ^ dur n x)
    fun _ _ _ => price_nn _ _)
  rw [← slice_count hn hc,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => by rw [(mem_filter.mp hx).2]

def StableBand (D u l : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∃ S ∈ Band.slots D n, l*Band.size n ≤ Band.number n S u

lemma band_exists :
    ∃ D u l : ℝ, 0 < D ∧ 0 < u ∧ 0 < l ∧ StableBand D u l := by
  obtain ⟨D,u,b,hd,hu,_,hb,h,_⟩ := Band.band_mass
  refine ⟨D,u,b,hd,hu,hb,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨S,hS,he⟩ := hn
  exact ⟨S,hS,he u le_rfl⟩

lemma band_reprice {D : ℝ} (h : S ∈ Band.slots D n) (hs : 0 < s) :
    exp (-s*(D*log 2))*orderAt s n ≤ Band.size n * price s ^ S := by
  have hh := (abs_le.mp (duration_log (Band.in_slots.mp h))).1
  rw [orderAt,scaleAt,Band.size,Band.entropyScale,rpow_def_of_pos (by norm_num : (0:ℝ) < 3),
    price_pow,← mul_assoc,mul_right_comm (exp _) (decay _),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (decay_pos _).le
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh hs.le]

theorem band_lower {D l : ℝ} (h : StableBand D u l) (hu : 0 < u) (hl : 0 < l) (hs : 0 < s) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b*orderAt s n ≤ Z s u n := by
  refine ⟨l * exp (-s*(D*log 2)),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn hp
  obtain ⟨S,hS,hg⟩ := hn
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (band_reprice hS hs) hl.le).trans
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hg (price_nn _ _)).trans (weighted_slice hp hu.le _ _)

lemma moment_Z (hn : 0 < n) (he : 0 < ε) (hs : theta-ε ≤ s) :
    Z s 0 n ≤ scaleAt s n * moment ε (max (s-theta) 0) n := by
  rw [Z,selected_zero,moment,mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨h₀,h₁⟩ := draw_both hn hx
  rw [reprice,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (scaleAt_pos _ _).le (price_nn _ _))
  rw [exp_le_exp,mul_assoc,← logGain]
  rcases le_total 0 (logGain n x) with hh|hh
  · rw [max_eq_left hh]
    exact le_add_of_nonneg_of_le (mul_nonneg he.le h₀)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)
  rw [max_eq_right hh,mul_zero,add_zero]
  have := mul_le_mul_of_nonpos_right (show -ε ≤ s-theta by linarith) hh
  linarith only [this,mul_le_mul_of_nonneg_left h₁ he.le]

theorem left_law (cert : Grid.Certificate) :
    ∃ ε : ℝ, 0 < ε ∧ ε < theta ∧ ∀ s : ℝ, theta-ε ≤ s → s < critical →
      Law s (orderAt s) := by
  obtain ⟨ε,he,h⟩ := critical_moment cert
  obtain ⟨D,u,l,_,hu,hl,hlow⟩ := band_exists
  have hθ := theta_pos
  refine ⟨min ε (theta/2),lt_min he (by positivity),
    lt_of_le_of_lt (min_le_right _ _) (by linarith),?_⟩
  intro s hs ht
  rw [critical_eq] at ht
  have hs' : 0 < s := by linarith [min_le_right ε (theta/2)]
  have hs₀ : theta-ε ≤ s := by linarith [min_le_left ε (theta/2)]
  obtain ⟨C,hC,H⟩ := h _ (le_max_right (s-theta) 0) (max_lt (by linarith) p_bias.1)
  refine law_of_estimates hs' (fun n => (orderAt_pos _ n).le) hu (band_lower hlow hu hl hs')
    ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 30] with n hn
  apply (moment_Z (n := n) (by omega) he hs₀).trans
  exact (mul_le_mul_of_nonneg_left (H n hn) (scaleAt_pos _ _).le).trans_eq
    (by unfold orderAt; ring)

end
end Collatz.Weights
