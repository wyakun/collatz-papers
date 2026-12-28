module

public import Histories.Stability

/-! Reassigning atoms to a countable set of coordinates. Convergence of total mass and of each coordinate implies convergence in the sum of absolute errors. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

variable {I : Type*} [DecidableEq I]

def put (a : I) (w : ℝ) (b : I) := if b = a then w else 0
def grouped (f : ℕ → ℝ) (g : ℕ → I) (b : I) := ∑' x, put (g x) (f x) b

lemma put_nn {w : ℝ} (hw : 0 ≤ w) (a b : I) : 0 ≤ put a w b := by
  unfold put; split <;> simp [hw]

lemma put_le {w : ℝ} (hw : 0 ≤ w) (a b : I) : put a w b ≤ w := by
  unfold put; split <;> simp [hw]

lemma grouped_nn {f : ℕ → ℝ} (hf : ∀ z, 0 ≤ f z) (g : ℕ → I) (b : I) :
    0 ≤ grouped f g b := tsum_nonneg (fun _ => put_nn (hf _) _ _)

theorem grouped_sum {f : ℕ → ℝ} (hf : ∀ z, 0 ≤ f z) (hs : Summable f) (g : ℕ → I) :
    Summable (grouped f g) ∧ ∑' b, grouped f g b = ∑' z, f z := by
  let F := fun z b => put (g z) (f z) b
  have hn : ∀ z, HasSum (F z) (f z) := fun z => hasSum_ite_eq (g z) (f z)
  have he : (fun z => ∑' b, F z b) = f := funext fun z => (hn z).tsum_eq
  have hp : Summable (uncurry F) := by
    apply (summable_prod_of_nonneg (fun p => put_nn (hf p.1) _ _)).mpr
    exact ⟨fun z => (hn z).summable,show Summable (fun z => ∑' b, F z b) by rwa [he]⟩
  refine ⟨?_,?_⟩
  · exact ((summable_prod_of_nonneg (f := fun p : I × ℕ => F p.2 p.1)
      (fun p => put_nn (hf p.2) _ _)).mp hp.prod_symm).2
  · exact hp.tsum_comm.trans (congrArg (fun h : ℕ → ℝ => ∑' z, h z) he)

lemma grouped_finite (g : ℕ → I) (n : ℕ) (b : I) :
    grouped (mass n) g b = ∑ x ∈ labels n, put (g x) (score n x) b := by
  rw [grouped,tsum_eq_sum (s := labels n)]
  · exact sum_congr rfl fun x hx => by rw [mass_eq hx]
  intro x hx
  simp [mass_out hx,put]

omit [DecidableEq I] in
lemma l1_identity {f g : I → ℝ} (hf : Summable f) (hg : Summable g)
    (hn : ∀ b, 0 ≤ f b) (hn' : ∀ b, 0 ≤ g b) :
    ∑' b, |f b - g b| = (∑' b, f b) + (∑' b, g b) - 2*(∑' b, min (f b) (g b)) := by
  have hm : Summable fun b => min (f b) (g b) :=
    Summable.of_nonneg_of_le (fun b => le_min (hn b) (hn' b)) (fun b => min_le_left _ _) hf
  rw [← hf.tsum_add hg,← hm.tsum_mul_left,← (hf.add hg).tsum_sub (hm.mul_left 2)]
  apply tsum_congr
  intro b
  rcases le_total (f b) (g b) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

variable {g : ℕ → I} {G : ℕ → ℕ → I}

lemma grouped_pointwise (h : ∀ z, Permanent z → ∀ᶠ n in atTop, G n z = g z) (b : I) :
    Tendsto (fun n => grouped (mass n) (G n) b) atTop (𝓝 (grouped atom g b)) := by
  unfold grouped
  apply tendsto_tsum_of_dominated_convergence envelope_summable
  · intro z
    by_cases hz : Permanent z
    · apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [h z hz,stable_mass z] with n he h'
      simp only [he,h']
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [vanishes hz] with n he
    simp [put,he,atom_zero hz]
  exact Eventually.of_forall fun n z => by
    rw [Real.norm_of_nonneg (put_nn (mass_nn n z) _ _)]
    exact (put_le (mass_nn _ _) _ _).trans (mass_envelope _ _)

theorem grouped_l1 (h : ∀ z, Permanent z → ∀ᶠ n in atTop, G n z = g z) :
    Tendsto (fun n => ∑' b, |grouped (mass n) (G n) b - grouped atom g b|) atTop (𝓝 0) := by
  obtain ⟨hs,he⟩ := grouped_sum atom_nn atom_summable g
  have ha := fun n => grouped_sum (mass_nn n) (mass_summable n) (G n)
  have hm := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n b => min (grouped (mass n) (G n) b) (grouped atom g b)) (g := grouped atom g)
    hs (fun b => by simpa only [min_self] using
      (grouped_pointwise h b).min (tendsto_const_nhds (x := grouped atom g b)))
    (Eventually.of_forall fun n b => by
      rw [Real.norm_of_nonneg (le_min (grouped_nn (mass_nn n) _ _) (grouped_nn atom_nn _ _))]
      exact min_le_right _ _)
  have ht := (board_limit.add_const (∑' b, grouped atom g b)).sub (hm.const_mul 2)
  rw [show total + (∑' b, grouped atom g b) - 2*(∑' b, grouped atom g b) = 0 by
    rw [he]; unfold total; ring] at ht
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [l1_identity (ha n).1 hs (grouped_nn (mass_nn n) _) (grouped_nn atom_nn _),
    (ha n).2, ← board_tsum]

end
end Collatz.Histories
