module
public import Crossings.Applications.Separation

/-! Uniform separation at specified dates (Proposition 5.1). -/
@[expose] public section
noncomputable section
namespace Crossings.Specified
open Filter Set Arithmetic External Geometry Real

open scoped Topology
variable {U : Ultrafilter ℕ}

variable {k d M m : ℕ} {P : Finset Pr} {δ ρ ε : ℝ}


def Lower (ε : ℝ) (N x : ℕ) (j : Fin k → ℕ) (p : Poly k) (b : ℤ) (a : Exp k) : Prop :=
  let y := atDates x j
  exp (-ε * N) * max |(b:ℝ)| |((mono y a : ℚ) : ℝ)| ≤
    |(MvPolynomial.eval y p : ℝ) - (b:ℝ)|

variable {N J x : ℕ → ℕ} {j : ℕ → Fin k → ℕ} {b : ℕ → ℤ} {p : ℕ → Poly k}
    {h : ℕ → ℝ} (W : Window U (Finite.size N) J x)

theorem no_fixed_failure (st : Schlickewei) (hm : 1 < m) (odd : Odd m)
    (hr : 0 < ρ) (hd : 0 < δ) (he : 0 < ε)
    (lim : W.scale.Rate h 0)
    (near : ∀ᶠ n in (U : Filter ℕ), Near m ρ (x n) (N n))
    (hj : ∀ᶠ n in (U : Filter ℕ), Interior m δ (N n) (j n))
    (inside : ∀ i, Window.Within U J (fun n => j n i))
    {s : Finset (Exp k)} (hs : ∀ᶠ n in (U : Filter ℕ), (p n).support = s)
    (ne : ∃ a ∈ s, a ≠ 0)
    (sep : ∀ᶠ n in (U : Filter ℕ), Separated δ (N n) (j n) s)
    (low : ∀ᶠ n in (U : Filter ℕ), Low (h n) (p n))
    (target : ∀ᶠ n in (U : Filter ℕ), Target d M P (h n) (b n))
    {a : Exp k} (ha : a ∈ s)
    (fail : ∀ᶠ n in (U : Filter ℕ), ¬Lower ε (N n) (x n) (j n) (p n) (b n) a) :
    False := by
  let t := fun i => limUnder (U : Filter ℕ) (fun n => (j n i:ℝ) / N n)
  have l (i) : Lim U (Finite.size N) (fun n => j n i) (t i) :=
    W.lim_under _ (inside i)
  have ht := interior_time W l hd hj
  obtain ⟨init,save⟩ := W.near_power hm hr near
  let u := fun i => W.power m / W.X (fun n => j n i)
  let y := fun i => W.N (fun n => j n i)
  have e (i) := W.power_comparison hm odd (inside i) (l i) init save (ht i).2
  have hu (i) : u i ≠ 0 := div_ne_zero (W.power_ne (zero_lt_one.trans hm)) (W.X_ne _)
  have gu (i) : Units.mk0 (u i) (hu i) ∈ W.scale.G := (e i).2.1
  have hy (i) : y i ≠ 0 := W.N_ne _
  have two (i) : W.scale.w v2 (u i) = -t i * log 2 := (e i).2.2.1
  have win (i) : W.scale.w none (u i) = -W.p (t i) := (e i).2.2.2.1
  have same (i) : W.scale.w none (y i) = W.scale.w none (u i) :=
    (W.N_inf (inside i) (l i)).trans (win i).symm
  have err (i) : W.scale.w none (u i) < W.scale.w none (y i - u i) :=
    (win i).trans_lt (e i).2.2.2.2
  have neg (i) : W.scale.w none (u i) < 0 := (win i).trans_lt (neg_neg_of_pos (e i).1)
  have n₂ (i) : W.scale.w v2 (u i) < 0 :=
    (two i).trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos (ht i).1) log_two_pos)
  obtain ⟨a₀,h₀,nonzero,hl,least⟩ := minimum_term W st u hu neg s ne
  obtain ⟨c,hc,poly⟩ := specialize_poly W hs lim low j inside
  let D := W.scale.data st
  let r := W.scale.w none (mono u a₀)
  have lo (f) (hf : f ∈ s) : r ≤ W.scale.w none (mono y f) :=
    (least f hf).trans_eq (D.strict_monomial none u y hu hy same (fun i => Or.inr (err i)) f).2.2.1.symm
  have bound := polynomial_bound D none y s c r hl lo
  obtain ⟨z,hz,ho,hv,close⟩ := W.scale.absorb (b := b) poly
    (specialize_mono W j inside a) hl bound (lo a ha) he
    (fail.mono fun n hn => le_of_not_ge hn)
  exact impossible D v2 none u y hu gu hy same err s c hc
    (distinct_weights W st u hu two l hd sep)
    (fun f _ nf => negative_mono W st u hu v2 n₂ f nf) a₀ h₀ nonzero least hl
    (target_algebraic W st hz lim target) ho hv close

/-- The bound for every supported exponent is equivalent to the bound
with the maximum over the support, including the constant term. -/
theorem separated_value (st : Schlickewei) (k d M : ℕ) (P : Finset Pr)
    (hm : 1 < m) (odd : Odd m) (hd : 0 < δ) (hr : 0 < ρ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℕ, 0 < x → Near m ρ x N →
      ∀ j : Fin k → ℕ, Interior m δ N j →
      ∀ p : Poly k, Nonconstant p → p.totalDegree ≤ d →
        Separated δ N j p.support → Low (η*N) p →
      ∀ b : ℤ, Target d M P (η*N) b → ∀ a ∈ p.support, Lower ε N x j p b a := by
  classical
  by_contra bad
  push Not at bad
  choose N hn x pos near j hj p np degree sep hc b hb a ha fail using
    fun n => bad (Finite.sequenceTolerance n) (Finite.tolerance_pos n) n
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have cof : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have grow : Tendsto N U atTop := (tendsto_atTop_mono hn tendsto_id).mono_left cof
  obtain ⟨J,⟨V⟩,inside⟩ := interior_window grow (Eventually.of_forall pos) hm hr
    (Eventually.of_forall near) hd (Eventually.of_forall hj)
  obtain ⟨s,hs⟩ := fixed_support (U := U) (p := p) (Eventually.of_forall degree)
  have ne : ∃ a ∈ s, a ≠ 0 := by
    obtain ⟨n,e⟩ := hs.exists
    rw [← e]
    exact np n
  have l : V.scale.Rate (Finite.cap N Finite.sequenceTolerance) 0 :=
    (Finite.tolerance_lim cof).congr' (V.grow_pos.mono fun n h =>
      (mul_div_cancel_right₀ (Finite.sequenceTolerance n) h.ne').symm)
  obtain ⟨t,ht,ea⟩ := fixed_term (s := s) (a := a) (hs.mono fun n e => e ▸ ha n)
  exact no_fixed_failure V st hm odd hr hd he l
    (Eventually.of_forall near) (Eventually.of_forall hj) inside hs ne
    (hs.mono fun n e => e ▸ sep n) (Eventually.of_forall hc) (Eventually.of_forall hb) ht
    (ea.mono fun n e => e ▸ fail n)

theorem Nonconstant.support {p : Poly k} (hp : Nonconstant p) : p.support.Nonempty := by
  obtain ⟨a,ha,_⟩ := hp
  exact ⟨_,ha⟩

/-- Proposition 5.1 with the maximum written out. All times, the
polynomial and the test integer may depend on the chosen window. -/
theorem specified_dates (st : Schlickewei) (k d M : ℕ) (P : Finset Pr)
    (hm : 1 < m) (odd : Odd m) (hd : 0 < δ) (hr : 0 < ρ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℕ, 0 < x → Near m ρ x N →
      ∀ j : Fin k → ℕ, Interior m δ N j →
      ∀ p : Poly k, ∀ hp : Nonconstant p, p.totalDegree ≤ d →
        Separated δ N j p.support → Low (η*N) p →
      ∀ b : ℤ, Target d M P (η*N) b →
        let y := atDates x j
        exp (-ε * N) * max |(b:ℝ)| (p.support.sup' hp.support (fun a => ((mono y a:ℚ):ℝ))) ≤
          |(MvPolynomial.eval y p : ℝ) - (b:ℝ)| := by
  obtain ⟨η,ηp,N₀,h⟩ := separated_value st k d M P hm odd hd hr he
  refine ⟨η,ηp,N₀,?_⟩
  intro N hn x pos near j hj p hp deg sep low b hb y
  let f := fun a => ((mono y a:ℚ):ℝ)
  obtain ⟨a,ha,l⟩ := p.support.exists_max_image f hp.support
  apply le_trans _ (h N hn x pos near j hj p hp deg sep low b hb a ha)
  exact mul_le_mul_of_nonneg_left (max_le_max_left _
    ((Finset.sup'_le hp.support f l).trans (le_abs_self _))) (exp_pos _).le

end Crossings.Specified
