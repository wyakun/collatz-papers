module

public import Weights.Transport
public import Records.BandLower

/-! Summing over distinct numbers of ones at a single bit length. This works at and above the critical bias. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates MeasureTheory
open B2.Band
variable {q K u : ℝ} {n m S r L R : ℕ}

lemma many_hits (hq : Bias q) (hn : 0 < n) (hu : 0 ≤ u) (S : ℕ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, n ≤ j) :
    ∑ j ∈ s, prob q (actual j u (S := S)) ≤ survive q u n := by
  have hd : (s : Set ℕ).PairwiseDisjoint (fun j => hit j u S) := by
    intro i _ j _ h
    exact Set.disjoint_left.mpr fun z hi hj => h (hi.1.1.symm.trans hj.1.1)
  apply (mul_le_mul_iff_right₀ hq.1).mp
  rw [← run_mass hq hn hu,mul_sum]
  simp only [← hit_mass hq]
  rw [← measureReal_biUnion_finset hd (fun _ _ => hit.meas _ _ _)]
  exact measureReal_mono (Set.iUnion₂_subset fun j hj =>
    fun z hz => run_mono hn (hs j hj) le_rfl ⟨S,hz⟩)

def fee (q K : ℝ) (L r : ℕ) := Change.codeC q K L * (r+1) * (2*(1-q))^r

lemma fee_pos (hq : Bias q) (K : ℝ) (L r : ℕ) : 0 < fee q K L r :=
  mul_pos (mul_pos (Change.codeC_pos hq _ _) (by positivity))
    (pow_pos (mul_pos (by norm_num) hq.compl.1) _)

lemma fee_sum (hq : Bias q) (hπ : Rates.slope ≤ q) (K : ℝ) (L : ℕ) : Summable (fee q K L) := by
  have hd : 0 < 2*(1-q) := by linarith only [hq.2]
  have hu : 2*(1-q) < 1 := by linarith only [hπ,slope_bounds.1]
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖2*(1-q)‖ < 1 by rwa [Real.norm_eq_abs,abs_of_pos hd])
  apply ((hs.add (summable_geometric_of_lt_one hd.le hu)).mul_left (Change.codeC q K L)).congr
  intro i
  unfold fee
  ring

def bill (q K : ℝ) (L n S : ℕ) :=
  ∑ r ∈ range (S+extra L+1), fee q K L r * survive q (margin L r) n

def good (K : ℝ) (L n S : ℕ) :=
  clean K (distance (n+L) S) L (S := S)

lemma charge (hq : Bias q) (hn : 0 < n) (hl : 0 < L) (s : Finset ℕ)
    (hs : ∀ j ∈ s, n ≤ j ∧ (L:ℝ)+2 ≤ distance (j+L) S) :
    ∑ j ∈ s, prob q (good K L j S) ≤ bill q K L n S := by
  have he (j : ℕ) (hj : j ∈ s) : prob q (good K L j S) ≤
      ∑ r ∈ range (S+extra L+1), prob q (represented j L r K (margin L r) (S := S)) := by
    apply union_prob _ hq
    intro w hw
    exact clean_code hw (hn.trans_le (hs j hj).1) hl rfl (gain_large hw.1 (hs j hj).2)
  apply (sum_le_sum he).trans
  rw [sum_comm]
  apply sum_le_sum
  intro r hr
  have ht : r ≤ S+extra L := Nat.le_of_lt_succ (mem_range.mp hr)
  apply (sum_le_sum fun j _ => Change.represented_cost hq ht j K).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (many_hits hq hn (margin_pos hl r).le _ _ fun j hj => (hs j hj).1) (fee_pos hq K L r).le

lemma truncate_sum {g : ℕ → ℝ} (hg : Summable g) (hp : ∀ j, 0 ≤ g j)
    (s : Finset ℕ) (R : ℕ) :
    (∑ j ∈ s with R ≤ j, g j) ≤ ∑' i, g (i+R) := by
  let t := s.filter (R ≤ ·)
  have hi : Set.InjOn (fun j => j-R) t := by
    intro x hx y hy h
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    dsimp only at h
    omega
  apply le_trans _ (((summable_nat_add_iff R).mpr hg).sum_le_tsum
    (t.image fun j => j-R) (fun _ _ => hp _))
  rw [sum_image hi]
  exact sum_le_sum fun j hj => by rw [Nat.sub_add_cancel (mem_filter.mp hj).2]

lemma bill_le (hq : Bias q) (hπ : Rates.slope ≤ q) (hn : 0 < n) (hl : 0 < L) (R S : ℕ) :
    bill q K L n S ≤ (∑' r, fee q K L r)*survive q (margin L R) n +
      (∑' r, fee q K L (r+R))*survive q 0 n := by
  let s := range (S+extra L+1)
  let f := fee q K L
  have h (r : ℕ) : f r * survive q (margin L r) n ≤ f r * survive q (margin L R) n +
      (if R ≤ r then f r * survive q 0 n else 0) := by
    have hp := (fee_pos hq K L r).le
    split
    · apply le_add_of_nonneg_of_le (mul_nonneg hp (survive_nn hq _ _))
      exact mul_le_mul_of_nonneg_left (survive_mono hq hn le_rfl le_rfl (margin_pos hl r).le) hp
    · rename_i he
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left (survive_mono hq hn le_rfl (margin_pos hl R).le
        (margin_anti hl (le_of_not_ge he))) hp
  have hp := fun i => (fee_pos hq K L i).le
  have hs := fee_sum hq hπ K L
  apply (sum_le_sum (s := s) fun i _ => h i).trans
  rw [sum_add_distrib,← sum_filter,← sum_mul,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hs.sum_le_tsum s fun _ _ => hp _) (survive_nn hq _ _))
    (mul_le_mul_of_nonneg_right (truncate_sum hs hp s R) (survive_nn hq _ _))

theorem charged_lower (hq : Bias q) (hπ : Rates.slope ≤ q) (hl : 0 < L) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, a*f n ≤ bill q K L n (2*n) ∧ survive q 0 n ≤ b*f n) :
    ∃ u c : ℝ, 0 < u ∧ 0 < c ∧ ∀ᶠ n in atTop, c*f n ≤ survive q u n := by
  let D := ∑' r, fee q K L r
  have hd : 0 < D := lt_of_lt_of_le (fee_pos hq K L 0)
    ((fee_sum hq hπ K L).le_tsum 0 fun _ _ => (fee_pos hq K L _).le)
  obtain ⟨R,hR⟩ := ((tendsto_sum_nat_add (fee q K L)).eventually
    (gt_mem_nhds (by positivity : 0 < a/2/b))).exists
  have hr : (∑' j, fee q K L (j+R))*b ≤ a/2 := ((lt_div_iff₀ hb).mp hR).le
  refine ⟨margin L R,a/2/D,margin_pos hl R,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hh hn
  have ht : 0 ≤ ∑' j, fee q K L (j+R) := tsum_nonneg fun _ => (fee_pos hq _ _ _).le
  have he := mul_le_mul_of_nonneg_left hh.2 ht
  have hu := hh.1.trans (bill_le hq hπ hn hl R _)
  rw [div_mul_eq_mul_div,div_le_iff₀ hd]
  unfold D
  linarith only [hu,he,mul_le_mul_of_nonneg_right hr (hf n)]

end
end Collatz.Weights
