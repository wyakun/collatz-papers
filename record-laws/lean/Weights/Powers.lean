module

public import Weights.Labels
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Power sums and total variation over the depth variable. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates Histories
open B2 (theta)
variable {s : ℝ}

theorem mass_convergence_of_sum (hS : Summable (topLabel s)) (hp : 0 < s) :
    Tendsto (fun n => ∑' x, |mass n x - Histories.atom x| ^ s) atTop (𝓝 0) := by
  have h (x : ℕ) : Tendsto (fun n => |mass n x - Histories.atom x| ^ s) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [stable_mass x] with n he
    simp [he,zero_rpow hp.ne']
  have ht (n x : ℕ) : ‖|mass n x - Histories.atom x| ^ s‖ ≤ topLabel s x := by
    obtain ⟨m,hm⟩ := (stable_mass x).exists
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),← hm]
    apply rpow_le_rpow (abs_nonneg _) _ hp.le
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (mass_nn m _)).trans (mass_peak _ _),
      (sub_le_self _ (mass_nn n _)).trans (mass_peak _ _)⟩
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ))
    (f := fun n x => |mass n x - Histories.atom x| ^ s) hS h (Eventually.of_forall ht)

lemma total_variation {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hg : Summable g) (hg' : ∀ x, 0 ≤ g x) (hf : ∀ n x, 0 ≤ f n x)
    (hz : ∀ n x, x ∉ labels n → f n x = 0) (hu : ∀ n x, f n x ≤ g x)
    (hd : ∀ n x, x ∈ labels n → f (n+1) x ≤ f n x) :
    Summable fun n => ∑' x, |f (n+1) x - f n x| := by
  let V (x n : ℕ) := |f (n+1) x - f n x|
  have ht (x n : ℕ) : V x n ≤
      2*(if arrival x = n+1 then g x else 0) + f n x - f (n+1) x := by
    unfold V
    by_cases h : x ∈ labels n
    · have he : arrival x ≠ n+1 := by have := arrival_le h; omega
      rw [abs_of_nonpos (sub_nonpos.mpr (hd n x h)),ite_eq_right he]
      linarith
    rw [hz _ _ h,sub_zero,abs_of_nonneg (hf _ _)]
    by_cases he : x ∈ labels (n+1)
    · rw [ite_eq_left (fresh_arrival (Finset.mem_sdiff.mpr ⟨he,h⟩))]
      linarith only [hu (n+1) x]
    rw [hz _ _ he]
    split <;> linarith [hg' x]
  have hb (x N : ℕ) : ∑ n ∈ range N, V x n ≤ 2*g x := by
    apply (sum_le_sum fun n _ => ht x n).trans
    simp only [add_sub_assoc,sum_add_distrib,← mul_sum,sum_range_sub' (fun i => f i x)]
    have hz' : f 0 x = 0 := hz _ _ fun h => (Nat.lt_irrefl 0) (mem_labels.mp h).1.depth
    have hj : (∑ i ∈ range N, if arrival x = i+1 then g x else 0) ≤ g x := by
      by_cases hm : arrival x-1 ∈ range N
      · rw [sum_eq_single_of_mem _ hm]
        · split <;> first | exact le_rfl | exact hg' _
        · intro i _ hi; exact ite_eq_right (by omega)
      rw [sum_eq_zero (fun i hi => ite_eq_right (by
        intro e
        apply hm
        simpa [e] using hi))]
      exact hg' _
    linarith [hf N x]
  have he (x : ℕ) : Summable (V x) := summable_of_sum_range_le (fun _ => abs_nonneg _) (hb x)
  have hs : Summable (fun p : ℕ × ℕ => V p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    refine ⟨he,Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) ?_
      (hg.mul_left 2)⟩
    exact fun x => le_of_tendsto (he x).hasSum.tendsto_sum_nat (Eventually.of_forall (hb x))
  exact hs.prod_symm.prod

theorem variation_of_sum (hS : Summable (topLabel s)) (hp : 0 < s) :
    Summable fun n => ∑' x, |mass (n+1) x ^ s - mass n x ^ s| := by
  exact total_variation (f := fun n x => mass n x ^ s)
    hS (top_nn _) (fun _ _ => rpow_nonneg (mass_nn _ _) _)
    (fun _ _ h => by rw [mass_out h,zero_rpow hp.ne'])
    (fun _ _ => rpow_le_rpow (mass_nn _ _) (mass_peak _ _) hp.le)
    (fun _ _ h => rpow_le_rpow (mass_nn _ _) (old_decrease h) hp.le)

theorem set_variation_of_sum (hS : Summable (invLabel s)) :
    Summable fun n => ∑ x ∈ symmDiff (labels n) (labels (n+1)), (x:ℝ)^(-s) := by
  let f := fun (n x : ℕ) => if x ∈ labels n then (x:ℝ)^(-s) else 0
  have hs : Summable fun n => ∑' x, |f (n+1) x - f n x| := by
    apply total_variation hS (inv_nn _)
    · intro n x; unfold f; split <;> positivity
    · exact fun n x h => ite_eq_right h
    · intro n x
      by_cases hx : x ∈ labels n
      · simp [f,hx,invLabel,show occurs x from ⟨_,hx⟩]
      rw [show f n x = 0 from ite_eq_right hx]
      exact inv_nn _ _
    intro n x hx
    rw [show f n x = (x:ℝ)^(-s) from ite_eq_left hx]
    unfold f
    split <;> first | exact le_rfl | positivity
  apply hs.congr
  intro n
  let t := symmDiff (labels n) (labels (n+1))
  rw [tsum_eq_sum (s := t) (fun x hx => by
    unfold t at hx
    simp only [mem_symmDiff] at hx
    by_cases h : x ∈ labels n
    · have hh : x ∈ labels (n+1) := by by_contra hv; exact hx (.inl ⟨h,hv⟩)
      simp [f,h,hh]
    have hh : x ∉ labels (n+1) := fun he => hx (.inr ⟨he,h⟩)
    simp [f,h,hh])]
  apply sum_congr rfl
  intro x hx
  have h : 0 ≤ (x:ℝ)^(-s) := by positivity
  rcases mem_symmDiff.mp hx with ht|ht <;> simp [f,ht.1,ht.2,abs_of_nonneg h]

theorem mass_convergence (cert : Grid.Certificate) (hs : theta ≤ s) :
    Tendsto (fun n => ∑' x, |mass n x - Histories.atom x| ^ s) atTop (𝓝 0) :=
  mass_convergence_of_sum (top_sum cert hs) (theta_pos.trans_le hs)

theorem power_variation (cert : Grid.Certificate) (hs : theta ≤ s) :
    Summable fun n => ∑' x, |mass (n+1) x ^ s - mass n x ^ s| :=
  variation_of_sum (top_sum cert hs) (theta_pos.trans_le hs)

theorem set_variation (cert : Grid.Certificate) :
    Summable fun n => ∑ x ∈ symmDiff (labels n) (labels (n+1)), (x:ℝ)^(-theta) :=
  set_variation_of_sum (entropy_summable cert)

end
end Collatz.Weights
