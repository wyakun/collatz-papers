module
public import Crossings.Arithmetic.Roots

/-! The outside logarithmic norm of a finite family. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Real External


section
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The maximum of the coordinate logarithms. We use this for families
with nonzero entries. -/
def topLog (v : Place) (z : I → ℚ) := Finset.univ.sup' Finset.univ_nonempty (fun i => lv v (z i))

theorem lv_top (v : Place) (z : I → ℚ) (i : I) : lv v (z i) ≤ topLog v z :=
  Finset.le_sup' (f := fun i => lv v (z i)) (Finset.mem_univ i)

theorem top_le (v : Place) (z : I → ℚ) {c : ℝ} (h : ∀ i, lv v (z i) ≤ c) :
    topLog v z ≤ c :=
  Finset.sup'_le _ _ fun i _ => h i

theorem top_eq (v : Place) (z : I → ℚ) {c : ℝ} (h : ∀ i, lv v (z i) = c) :
    topLog v z = c := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact le_antisymm (top_le _ _ fun j => (h j).le) ((h i).symm.le.trans (lv_top v z i))

theorem cost_exists (S : Finset Place) (z : I → ℚ) :
    ∃ a : ℝ, ∀ᶠ T : Finset Place in atTop, ∑ v ∈ T \ S, topLog v z = a := by
  have all : ∀ᶠ T : Finset Place in atTop, ∀ i, ∀ v ∉ T, lv v (z i) = 0 :=
    eventually_all.mpr fun i => lv_finite _
  obtain ⟨T,ht⟩ := all.exists
  refine ⟨∑ v ∈ T \ S, topLog v z, ?_⟩
  filter_upwards [eventually_ge_atTop T] with R hr
  symm
  apply Finset.sum_subset (Finset.sdiff_subset_sdiff hr (le_refl S))
  intro v hv gn
  exact top_eq v z fun i => ht i v fun g => gn (Finset.mem_sdiff.mpr
    ⟨g,(Finset.mem_sdiff.mp hv).2⟩)

def cost (S : Finset Place) (z : I → ℚ) : ℝ := (cost_exists S z).choose

theorem cost_eq (S : Finset Place) (z : I → ℚ) :
    ∀ᶠ T : Finset Place in atTop, ∑ v ∈ T \ S, topLog v z = cost S z :=
  (cost_exists S z).choose_spec

theorem cost_mono (S : Finset Place) {z : I → ℚ} {y : J → ℚ}
    (h : ∀ v ∉ S, topLog v z ≤ topLog v y) : cost S z ≤ cost S y := by
  obtain ⟨T,ht,gt⟩ := ((cost_eq S z).and (cost_eq S y)).exists
  rw [← ht,← gt]
  exact Finset.sum_le_sum fun v hv => h v (Finset.mem_sdiff.mp hv).2

theorem cost_upper (S : Finset Place) (z : I → ℚ) :
    cost S z ≤ ∑ i, tail S (z i) := by
  have all : ∀ᶠ T : Finset Place in atTop, ∀ i,
      ∑ v ∈ T \ S, lp v (z i) = tail S (z i) := eventually_all.mpr fun _ => tail_eq _ _
  obtain ⟨T,ht,gt⟩ := ((cost_eq S z).and all).exists
  rw [← ht,← Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => gt i), Finset.sum_comm]
  exact Finset.sum_le_sum fun v _ => top_le _ _ fun i =>
    (le_max_left _ 0).trans (Finset.single_le_sum
      (f := fun j => lp v (z j)) (fun _ _ => lp_nonneg _ _) (Finset.mem_univ i))

theorem cost_lower (S : Finset Place) (z : I → ℚ) (i : I) :
    -ratHeight (z i) ≤ cost S z := by
  obtain ⟨T,ht,gt⟩ := ((cost_eq S z).and (tail_eq S (z i)⁻¹)).exists
  rw [← ht,neg_le]
  apply le_trans _ (by simpa using tail_le S (z i)⁻¹ : tail S (z i)⁻¹ ≤ ratHeight (z i))
  rw [← gt,←Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [lp,lv_inv]
  exact (neg_le_neg (lv_top v z i)).trans (le_max_left _ _)

theorem cost_tensor (S : Finset Place) {z : I → ℚ} {g : J → ℚ}
    (hz : ∀ i, z i ≠ 0) (hg : ∀ j, g j ≠ 0) :
    cost S (fun p : I × J => z p.1 * g p.2) ≤ cost S z + cost S g := by
  obtain ⟨T,ht,gt,kt⟩ := ((cost_eq S (fun p : I × J => z p.1 * g p.2)).and
    ((cost_eq S z).and (cost_eq S g))).exists
  rw [← ht,← gt,← kt,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  apply top_le
  rintro ⟨i,j⟩
  rw [lv_mul v (hz i) (hg j)]
  exact add_le_add (lv_top _ _ _) (lv_top _ _ _)
end

namespace Scale
variable {U : Ultrafilter ℕ} (s : Scale U)
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def A (S : Finset Place) (z : I → s.L) : ℝ :=
  s.rate (fun n => cost S (fun i => s.realiz (z i) n))

theorem A_spec (S : Finset Place) (z : I → s.L) :
    s.Rate (fun n => cost S (fun i => s.realiz (z i) n)) (s.A S z) := by
  apply Bdd.rate_abs
  apply (rate_sum Finset.univ fun i _ => s.h_spec (z i)).bdd.mono
  filter_upwards with n
  rw [abs_le]
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨le_trans (neg_le_neg (Finset.single_le_sum (f := fun j => ratHeight
    (s.realiz (z j) n)) (fun _ _ => ht_nonneg _) (Finset.mem_univ i))) (cost_lower S (fun j => s.realiz (z j) n) i),?_⟩
  exact (cost_upper S (fun j => s.realiz (z j) n)).trans (Finset.sum_le_sum fun _ _ => tail_le _ _)

theorem A_spec' (S : Finset Place) {z : I → s.L} {f : I → ℕ → ℚ}
    (h : ∀ i, seq U (f i) = (z i).val) :
    s.Rate (fun n => cost S (fun i => f i n)) (s.A S z) := by
  apply (s.A_spec S z).congr
  filter_upwards [eventually_all.mpr fun i => s.realiz_eq (h i)] with n hn
  exact congrArg (cost S) (funext fun i => (hn i).symm)

theorem A_upper (S : Finset Place) (z : I → s.L) :
    s.A S z ≤ ∑ i, s.E S (z i) :=
  (s.A_spec S z).le (rate_sum Finset.univ fun i _ => s.E_spec S (z i))
    (Eventually.of_forall fun _ => cost_upper _ _)

theorem A_comp (S : Finset Place) (z : I → s.L) (f : J → I) :
    s.A S (z ∘ f) ≤ s.A S z :=
  (s.A_spec S _).le (s.A_spec S _)
    (Eventually.of_forall fun n => cost_mono S fun v _ => top_le v _ fun j =>
      lv_top v (fun i => s.realiz (z i) n) (f j))

theorem A_tensor (S : Finset Place) {z : I → s.L} {g : J → s.L}
    (hz : ∀ i, z i ≠ 0) (hg : ∀ j, g j ≠ 0) (hk : ∀ j, g j ∈ s.K) :
    s.A S (fun p : I × J => z p.1 * g p.2) ≤ s.A S z := by
  have a := s.A_spec' S (z := fun p : I × J => z p.1 * g p.2)
    (f := fun p n => s.realiz (z p.1) n * s.realiz (g p.2) n)
    (fun p => show seq U (s.realiz (z p.1)) * seq U (s.realiz (g p.2)) = _ by simp)
  have b : s.A S g ≤ 0 := by
    apply (s.A_upper S g).trans
    apply Finset.sum_nonpos
    intro j _
    exact ((s.E_spec S (g j)).le (s.h_spec (g j)) (Eventually.of_forall fun _ =>
      tail_le _ _)).trans_eq ((s.mem_K _).mp (hk j))
  apply le_trans _ (add_le_of_nonpos_right b)
  apply a.le ((s.A_spec S z).add (s.A_spec S g))
  filter_upwards [eventually_all.mpr fun i => s.realiz_nz (hz i),
    eventually_all.mpr fun j => s.realiz_nz (hg j)] with n h1 h2
  exact cost_tensor S (z := fun i => s.realiz (z i) n) (g := fun j => s.realiz (g j) n) h1 h2

end Scale

end Crossings.Arithmetic
