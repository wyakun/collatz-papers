import Energy.Entropy.Sandwich
import Energy.Entropy.Density

/-!
The lower bound requires a density at a single parameter. The limit theorem
requires a sequence of such parameters and makes no claim of their existence.
-/

namespace Energy.Entropy
open Real Filter Topology
noncomputable section

def FromBelow (t : ℝ) : Prop :=
  ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
    ∀ i, u i ∈ Set.Ioo (0:ℝ) t ∧ HasDensity (u i)

theorem lower (hm : Mixing) (hp : PairMoment) {θ b : ℝ} (hθ : θ ∈ Set.Ioo (0:ℝ) (3/4))
    (hf : HasDensity θ) (hb : divergence θ < b) :
    (∃ B : ℝ, ∀ᶠ H : ℝ in atTop, slope*(log H/b)-B ≤ overlapLimit H) ∧
    (∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      log m / b - B ≤ (m:ℝ) - (d+m:ℕ)*totalVariation m d) := by
  have ht : θ ∈ Set.Ioo (0:ℝ) 1 := ⟨hθ.1,lt_trans hθ.2 (by norm_num)⟩
  have h := regular_of_density hf
  have h0 := (divergence_pos hθ).trans hb
  obtain ⟨C,_,hC⟩ := improved_overlap hm hp ht h h0 hb
  obtain ⟨D,_,hD⟩ := improved_deficit hm hp ht h h0 hb
  exact ⟨⟨C,hC⟩,D,hD⟩

lemma approach (hm : Mixing) (hp : PairMoment) {t b : ℝ} (h : Critical t)
    (hs : FromBelow t) (hb : divergence t < b) :
    (∃ B : ℝ, ∀ᶠ H : ℝ in atTop, slope*(log H/b)-B ≤ overlapLimit H) ∧
    (∃ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ d : ℕ,
      log m / b - B ≤ (m:ℝ) - (d+m:ℕ)*totalVariation m d) := by
  obtain ⟨u,hu,hs⟩ := hs
  have ht : t ∈ Set.Ioo (0:ℝ) 1 := ⟨(critical_range h).1,lt_trans h.1.2 (by norm_num)⟩
  obtain ⟨i,hi⟩ := (((divergence_continuous ht).tendsto.comp hu).eventually_lt_const hb).exists
  exact lower hm hp (θ := u i) ⟨(hs i).1.1,(hs i).1.2.trans h.1.2⟩ (hs i).2 hi

theorem limits (hm : Mixing) (hp : PairMoment) {t : ℝ} (h : Critical t) (hs : FromBelow t) :
    Tendsto (fun H => overlapLimit H / log H) atTop (𝓝 (slope / divergence t)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      |((m:ℝ) - n*totalVariation m (n-m)) / log m - 1 / divergence t| < ε := by
  have ha := divergence_pos (critical_range h)
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    have h' := sandwich (f := fun H (_ : Unit) => overlapLimit H)
      (c := slope) tendsto_log_atTop ha
      (fun b hb => by simpa only [forall_const] using (approach hm hp h hs hb).1)
      (fun b hb hd => by simpa only [forall_const] using (upper hm hp h hb hd).1) ε he
    filter_upwards [h'] with H hH
    simpa only [Real.dist_eq] using hH ()
  intro ε he
  have ht : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' := sandwich (f := fun m d : ℕ => (m:ℝ) - (d+m:ℕ)*totalVariation m d)
    (c := 1) ht ha
    (fun b hb => by simpa only [one_mul] using (approach hm hp h hs hb).2)
    (fun b hb hd => by simpa only [one_mul] using (upper hm hp h hb hd).2) ε he
  filter_upwards [h'] with m hy
  intro n hn
  simpa only [Nat.sub_add_cancel hn] using hy (n-m)

end
end Energy.Entropy
