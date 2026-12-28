module
public import Crossings.Finite.Bernoulli
public import Crossings.Finite.Laws

/-! Application to the representative in [2^N, 2^(N+1)).
Only the positive drift is used to control the minimum. For a typical
sample, all sufficiently late prefixes already have nonnegative drift. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry MeasureTheory
variable {Ω : Type*} {ω : Ω} {X : ℕ → Ω → Fin 2}
    {x : ℕ → ℕ} {N : ℕ} {p κ : ℝ}


def Representative (X : ℕ → Ω → Fin 2) (ω : Ω) (N x : ℕ) : Prop :=
  2^N ≤ x ∧ x < 2^(N+1) ∧ word N x = piece X 0 N ω

theorem representative_unique (X : ℕ → Ω → Fin 2) (ω : Ω) (N : ℕ) :
    ∃! x, Representative X ω N x := by
  obtain ⟨x,lo,hi,eq⟩ := realize_bits (piece X 0 N ω)
  refine ⟨x,⟨lo,hi,eq⟩,?_⟩
  intro y hy
  obtain ⟨ly,hy,ey⟩ := hy
  have h := (word_iff N x y).mp (eq.trans ey.symm)
  rw [pow_succ] at hi hy
  rcases le_total x y with le|le
  · have e := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' le).mp h)
      (show y-x < 2^N by omega)
    omega
  · have e := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' le).mp h.symm)
      (show x-y < 2^N by omega)
    omega

theorem Representative.subword {x i L : ℕ} (h : Representative X ω N x) (le : i+L ≤ N) :
    word L (step^[i] x) = piece X i L ω := by
  funext j
  have e := congrFun h.2.2 ⟨i+j.val,by omega⟩
  have it : step^[i+j.val] x = step^[j.val] (step^[i] x) := by
    rw [Nat.add_comm,iterate_add_apply]
  simpa only [piece,word,Nat.zero_add,it] using e

theorem Representative.error {x i : ℕ} (h : Representative X ω N x) (le : i ≤ N) :
    let δ := bits (step^[i] x) - ((N:ℝ) + ones (piece X 0 i ω)*gamma - i)
    0 ≤ δ ∧ δ ≤ 2 := by
  have e : word i x = piece X 0 i ω :=
    h.subword (i:=0) (by simpa using le)
  simpa only [e] using bit_error h.1 h.2.1 i le

theorem Representative.start {x : ℕ} (h : Representative X ω N x) :
    bits x ≤ N + 2 := by
  simpa [ones,sub_le_iff_le_add,add_comm] using (h.error (Nat.zero_le N)).2

theorem Representative.noword {x : ℕ} (h : Representative X ω N x)
    (good : ∀ i L, i+L ≤ N → κ*N ≤ L → ¬ SmallWord (piece X i L ω) p) :
    NoLong x N p κ := by
  intro i L le lg
  rw [h.subword le]
  exact good _ _ le lg

def rise (x N : ℕ) : ℝ := bits (step^[N] x) - bitMin x N

theorem positive_drift (hp : 1/gamma < p) : 0 < gamma*p-1 := by
  have e := (div_lt_iff₀ (zero_lt_one.trans gamma_range.1)).mp hp
  linarith

theorem minimum_bound (rep : ∀ N, Representative X ω N (x N))
    (hp : 1/gamma < p)
    (t : Tendsto (fun n => ((ones (piece X 0 n ω)):ℝ)/n) atTop (𝓝 p)) :
    ∃ M : ℕ, ∀ N, N - (M:ℝ) ≤ bitMin (x N) N ∧ bitMin (x N) N ≤ (N:ℝ)+2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((t.eventually (lt_mem_nhds hp)).and
    (eventually_gt_atTop 0))
  refine ⟨M,fun N => ⟨?_,?_⟩⟩
  · obtain ⟨i,hi,e⟩ := (bitMin_spec (x N) N).1
    dsimp only at e
    have l := ((rep N).error hi.2).1
    by_cases m : M ≤ i
    · obtain ⟨d,g⟩ := hM _ m
      have l' := (div_lt_div_iff₀ (zero_lt_one.trans gamma_range.1)
        (show (0:ℝ) < i by exact_mod_cast g)).mp d
      linarith [Nat.cast_nonneg (α:=ℝ) M]
    · have im : (i:ℝ) ≤ M := by exact_mod_cast (le_of_not_ge m)
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (ones (piece X 0 i ω)))
        (zero_lt_one.trans gamma_range.1).le]
  · exact (bitMin_le (x N) (Nat.zero_le N)).trans (rep N).start

theorem random_rise (rep : ∀ N, Representative X ω N (x N)) (hp : 1/gamma < p)
    (t : Tendsto (fun n => ((ones (piece X 0 n ω)):ℝ)/n) atTop (𝓝 p)) :
    Tendsto (fun N => rise (x N) N / (N:ℝ)) atTop (𝓝 (gamma*p-1)) := by
  obtain ⟨M,hm⟩ := minimum_bound rep hp t
  have r := (t.const_mul gamma).sub_const 1
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have lo := r.sub (inv.const_mul 2)
  have hi := r.add (inv.const_mul (2+(M:ℝ)))
  rw [mul_zero,sub_zero] at lo
  rw [mul_zero,add_zero] at hi
  apply Tendsto.squeeze' lo hi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have g : (0:ℝ) < n := by exact_mod_cast hn
    rw [rise,le_div_iff₀ g,sub_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ g.ne',
      mul_assoc,inv_mul_cancel₀ g.ne']
    linarith [((rep n).error le_rfl).1,(hm n).2]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have g : (0:ℝ) < n := by exact_mod_cast hn
    rw [rise,div_le_iff₀ g,add_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ g.ne',
      mul_assoc,inv_mul_cancel₀ g.ne']
    linarith [((rep n).error le_rfl).2,(hm n).1]

def bandLevels (x N : ℕ) : Finset ℕ :=
  levels (bitMin x N) (bits (step^[N] x))

theorem full_band {x : ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (t : Tendsto (fun N => rise (x N) N / (N:ℝ)) atTop (𝓝 d)) :
    ∀ᶠ N in atTop, Band (x N) N (bitMin (x N) N) (bits (step^[N] (x N))) := by
  filter_upwards [t.eventually (lt_mem_nhds hd),eventually_gt_atTop 0] with N h g
  have e := (lt_div_iff₀ (show (0:ℝ) < N by exact_mod_cast g)).mp h
  rw [zero_mul] at e
  exact ⟨le_rfl,sub_pos.mp e,le_rfl⟩

theorem bandLevels_lim {d : ℝ} (hd : 0 < d)
    (t : Tendsto (fun N => rise (x N) N / (N:ℝ)) atTop (𝓝 d)) :
    Tendsto (fun N => ((bandLevels (x N) N).card : ℝ) / N) atTop (𝓝 d) := by
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have l := t.sub inv
  have u := t.add inv
  rw [sub_zero] at l
  rw [add_zero] at u
  apply Tendsto.squeeze' l u
  · filter_upwards [full_band hd t] with n h
    simpa only [bandLevels,rise,sub_div,one_div] using div_le_div_of_nonneg_right
      (levels_card h.left_nonneg h.2.1).1 (Nat.cast_nonneg n)
  · filter_upwards [full_band hd t] with n h
    simpa only [bandLevels,rise,add_div,one_div] using div_le_div_of_nonneg_right
      (levels_card h.left_nonneg h.2.1).2 (Nat.cast_nonneg n)

def worstLevels (k : ℕ) (C : Format) (s x N : ℕ) (β : ℝ) : ℕ :=
  best s (fun B => levelCount k C B x N (bitMin x N) (bits (step^[N] x)) β)

theorem worstLevels_le (k : ℕ) (C : Format) (s x N : ℕ) (β : ℝ) :
    worstLevels k C s x N β ≤ (bandLevels x N).card ^ k :=
  (best_le _ (show (∅ : Finset ℂ).card ≤ s by simp)).trans (number_le _ _ _)

theorem typical_lower (rep : ∀ N, Representative X ω N (x N))
    (clean : AvoidsLong X κ ω) {d : ℝ} (hd : 0 < d)
    (t : Tendsto (fun N => rise (x N) N / (N:ℝ)) atTop (𝓝 d))
    {k s : ℕ} {C : Format} (full : FullLength k C s 3 κ)
    {β : ℕ → ℝ} (small : Tendsto β atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (max (rise (x n) n / n - δ) 0)^k ≤
      (worstLevels k C s (x n) n (β n):ℝ) / (n:ℝ)^k := by
  obtain ⟨b,hb,M,h⟩ := full δ hδ
  filter_upwards [full_band hd t,clean b hb,small.eventually (gt_mem_nhds hb),
    eventually_ge_atTop M,eventually_gt_atTop 0] with n band avoid lb ng pn
  have p : (0:ℝ) < n := by exact_mod_cast pn
  have u : bits (x n) ≤ 3*n := by
    linarith [(rep n).start,show (1:ℝ) ≤ n by exact_mod_cast pn]
  obtain ⟨B,hB,e⟩ := best_attained s (fun B =>
    levelCount k C B (x n) n (bitMin (x n) n) (bits (step^[n] (x n))) (β n))
  have pos := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^n) (rep n).1
  have q := h n ng _ pos _ _ band u ((rep n).noword avoid) B hB
  have le : levelCount k C B (x n) n (bitMin (x n) n) (bits (step^[n] (x n))) b ≤
      worstLevels k C s (x n) n (β n) :=
    le_trans (number_mono fun _ _ hl => Levels.mono hl (Finset.Subset.refl _) lb.le) e.le
  have w := div_le_div_of_nonneg_right (q.trans (Nat.cast_le.mpr le)) (pow_pos p k).le
  rw [← div_pow,← max_div_div_right p.le,zero_div,sub_div,mul_div_cancel_right₀ _ p.ne'] at w
  exact w


theorem typical_rate (rep : ∀ N, Representative X ω N (x N))
    (clean : AvoidsLong X κ ω) {d : ℝ} (hd : 0 < d)
    (t : Tendsto (fun N => rise (x N) N / (N:ℝ)) atTop (𝓝 d))
    {k s : ℕ} {C : Format} (full : FullLength k C s 3 κ)
    {β : ℕ → ℝ} (small : Tendsto β atTop (𝓝 0)) :
    Tendsto (fun n => (worstLevels k C s (x n) n (β n):ℝ) / (n:ℝ)^k)
      atTop (𝓝 (d^k)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have l := (((tendsto_const_nhds (x:=d)).sub
      (tolerance_lim (le_refl atTop))).max (tendsto_const_nhds (x:=0))).pow k
    rw [sub_zero,max_eq_left hd.le] at l
    obtain ⟨m,hm⟩ := (l.eventually (lt_mem_nhds hr)).exists
    have q := ((t.sub_const (sequenceTolerance m)).max (tendsto_const_nhds (x:=0))).pow k
    filter_upwards [q.eventually (lt_mem_nhds hm),
      typical_lower rep clean hd t full small (tolerance_pos m)] with n a b
    exact lt_of_lt_of_le a b
  · intro r hr
    filter_upwards [((bandLevels_lim hd t).pow k).eventually (gt_mem_nhds hr)] with n hn
    have e := worstLevels_le k C s (x n) n (β n)
    have g := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr e)
      (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) k)
    rw [Nat.cast_pow,← div_pow] at g
    exact g.trans_lt hn

theorem typical_fraction (rep : ∀ N, Representative X ω N (x N))
    (clean : AvoidsLong X κ ω) {d : ℝ} (hd : 0 < d)
    (t : Tendsto (fun N => rise (x N) N / (N:ℝ)) atTop (𝓝 d))
    {k s : ℕ} {C : Format} (full : FullLength k C s 3 κ)
    {β : ℕ → ℝ} (small : Tendsto β atTop (𝓝 0)) :
    Tendsto (fun n => (worstLevels k C s (x n) n (β n):ℝ) /
      ((bandLevels (x n) n).card:ℝ)^k) atTop (𝓝 1) := by
  have h := (typical_rate rep clean hd t full small).div ((bandLevels_lim hd t).pow k)
    (pow_pos hd k).ne'
  rw [div_self (pow_pos hd k).ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply,div_pow,div_div_div_cancel_right₀ (by positivity : (n:ℝ)^k ≠ 0)]

/-- Proposition 6.3. The full-measure set is simultaneous in the
format, the arity, the list bound, and the entire tolerance sequence.
The minimum within the fraction expresses uniformity in every list. -/
theorem Lawful.random (law : Lawful) [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : Bernoulli μ X p) (hp : 1/gamma < p) (p1 : p < 1) :
    ∀ᵐ ω ∂μ, ∀ x : ℕ → ℕ, (∀ N, Representative X ω N (x N)) →
      Tendsto (fun N => rise (x N) N / (N:ℝ)) atTop (𝓝 (gamma*p-1)) ∧
      ∀ k : ℕ, 0 < k → ∀ (C : Format) (s : ℕ) (β : ℕ → ℝ),
        Tendsto β atTop (𝓝 0) →
        Tendsto (fun n => (worstLevels k C s (x n) n (β n):ℝ) /
          ((bandLevels (x n) n).card:ℝ)^k) atTop (𝓝 1) := by
  obtain ⟨κ,pκ,typ⟩ := h.typical hp p1
  filter_upwards [typ] with ω hw
  intro x rep
  have t := random_rise rep hp hw.2
  exact ⟨t,fun _ hk C s _ sm => typical_fraction rep hw.1 (positive_drift hp) t
    (law.full hk C s _ pκ) sm⟩


end Finite
end Crossings
