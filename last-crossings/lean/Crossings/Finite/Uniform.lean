module
public import Crossings.Finite.Testing

/-! Compactness and uniformity of the two finite assertions.
The limiting mass and independence enter separately from the passage
to one tolerance for all sufficiently long windows. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry MeasureTheory

variable {k s : ℕ} {U : Ultrafilter ℕ} {N x : ℕ → ℕ} {C : Format}
    {B : ℕ → Finset ℂ} {β a b : ℕ → ℝ} {σ A D τ : ℝ} {o : Bool}

theorem window_exists (cof : (U : Filter ℕ) ≤ atTop)
    (grow : Tendsto N (U : Filter ℕ) atTop) (pos : ∀ᶠ n in (U : Filter ℕ), 0 < x n)
    {L : ℝ} (bd : ∀ᶠ n in (U : Filter ℕ), bits (x n) ≤ L * N n) :
    Nonempty (Window U (size N) N x) := by
  have g : Tendsto (size N) U atTop := tendsto_natCast_atTop_atTop.comp grow
  have gp := g.eventually (eventually_gt_atTop 0)
  have t : Lim U (size N) N 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [gp] with n hn
    exact (div_self hn.ne').symm
  have h : ∀ᶠ n in (U : Filter ℕ), ht (x n) 0 / size N n ∈ Set.Icc 0 (L*Real.log 2) := by
    filter_upwards [gp,bd] with n hn hb
    refine ⟨div_nonneg (ht_nonneg _ _) hn.le,(div_le_iff₀ hn).mpr ?_⟩
    rw [ht_eq_bits,iterate_zero,id_eq,mul_right_comm L]
    exact mul_le_mul_of_nonneg_right hb log_two_pos.le
  exact ⟨⟨cof,g,pos,1,t,_,ultra_bound h⟩⟩

theorem bit_min_lim (W : Window U (size N) N x) :
    Ends U N (fun n => bitMin (x n) (N n)) W.h₀ := by
  simpa only [Ends,ht_min_eq] using W.h₀_lim

theorem bit_end_lim (W : Window U (size N) N x) :
    Ends U N (fun n => bits (step^[N n] (x n))) W.θ := by
  simpa only [Ends,ht_eq_bits] using W.p_end

theorem bit_start_lim (W : Window U (size N) N x) :
    Ends U N (fun n => bits (x n)) W.p₀ := by
  simpa only [Ends,ht_eq_bits,iterate_zero,id_eq] using W.initial

theorem ends_mono (W : Window U (size N) N x) (lo : Ends U N a A)
    (hi : Ends U N b D) (le : ∀ᶠ n in (U : Filter ℕ), a n ≤ b n) : A ≤ D := by
  apply le_of_tendsto_of_tendsto lo hi
  filter_upwards [W.grow_pos,le] with n hn hl
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl log_two_pos.le) hn.le

theorem ends_iff : Ends U N a A ↔
    Tendsto (fun n => a n / size N n) (U : Filter ℕ) (𝓝 (A/Real.log 2)) := by
  constructor
  · intro h
    simpa only [mul_div_right_comm _ (Real.log 2),div_mul_cancel₀ _ log_two_pos.ne']
      using h.div_const (Real.log 2)
  · intro h
    simpa only [Ends,mul_div_right_comm _ (Real.log 2),div_mul_cancel₀ _ log_two_pos.ne']
      using h.mul_const (Real.log 2)

theorem band_ends (W : Window U (size N) N x)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n)) :
    ∃ A D, Ends U N a A ∧ Ends U N b D ∧ W.h₀ ≤ A ∧ A ≤ D ∧ D ≤ W.θ := by
  have aux (z : ℕ → ℝ) (h : ∀ᶠ n in (U : Filter ℕ),
      bitMin (x n) (N n) ≤ z n ∧ z n ≤ bits (step^[N n] (x n))) :
      ∃ t, Ends U N z t := by
    refine ⟨_,ultra_sandwich (bit_min_lim W) (bit_end_lim W) ?_⟩
    filter_upwards [W.grow_pos,h] with n g hn
    exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn.1 log_two_pos.le) g.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn.2 log_two_pos.le) g.le⟩
  obtain ⟨A,ha⟩ := aux a (band.mono fun _ h => ⟨h.1,h.2.1.le.trans h.2.2⟩)
  obtain ⟨D,hb⟩ := aux b (band.mono fun _ h => ⟨h.1.trans h.2.1.le,h.2.2⟩)
  exact ⟨A,D,ha,hb,ends_mono W (bit_min_lim W) ha (band.mono fun _ h => h.1),
    ends_mono W ha hb (band.mono fun _ h => h.2.1.le),
    ends_mono W hb (bit_end_lim W) (band.mono fun _ h => h.2.2)⟩

/-- The two gains. The odd-start variant first subtracts the left level. -/
def gain (o : Bool) (σ a b : ℝ) : ℝ := if o then (b-a)/σ else b/σ-a

theorem gain_lim (o : Bool) (σ : ℝ) (lo : Ends U N a A) (hi : Ends U N b D) :
    Tendsto (fun n => gain o σ (a n) (b n) / size N n) (U : Filter ℕ)
      (𝓝 (gain o σ A D / Real.log 2)) := by
  have l := ends_iff.mp lo
  have h := ends_iff.mp hi
  cases o
  · simpa only [gain,Bool.false_eq_true,ite_false,sub_div,div_right_comm _ σ]
      using (h.div_const σ).sub l
  · simpa only [gain,ite_true,div_right_comm _ σ,sub_div]
      using (h.sub l).div_const σ

theorem gain_pos_lt (hs : 1 ≤ σ) (ha : 0 ≤ A) (pos : 0 < gain o σ A D) : A < D := by
  have g : 0 < σ := by linarith
  cases o <;> simp only [gain,Bool.false_eq_true,ite_false,ite_true] at pos
  · exact (by nlinarith : A ≤ A*σ).trans_lt ((lt_div_iff₀ g).mp (sub_pos.mp pos))
  · exact sub_pos.mp ((zero_mul σ) ▸ (lt_div_iff₀ g).mp pos)

def sequenceTolerance (n : ℕ) : ℝ := 1 / (n+1:ℝ)
theorem tolerance_pos (n : ℕ) : 0 < sequenceTolerance n := by unfold sequenceTolerance; positivity
theorem tolerance_lim {l : Filter ℕ} (h : l ≤ atTop) :
    Tendsto sequenceTolerance l (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left h

/-- A limiting sample in a sub-band of the normalized levels. -/
def LevelMass (k : ℕ) (W : Window U (size N) N x) (C : Format)
    (B : ℕ → Finset ℂ) (β : ℕ → ℝ) (A D r : ℝ) : Prop :=
  ∃ S : Set ℝ, MeasurableSet S ∧
    (∀ y ∈ S, y ∈ Set.Ioo A D ∧ y ∈ W.band ∧ ContinuousAt W.q y) ∧
    (∀ᵐ v ∂volume, v ∈ cube k S → Samples U C B β x N (W.q ∘ v)) ∧
    r ≤ volume.real S

/-- A limiting sample in normalized time. -/
def DateMass (k : ℕ) (W : Window U (size N) N x) (C : Format)
    (B : ℕ → Finset ℂ) (β : ℕ → ℝ) (r : ℝ) : Prop :=
  ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Ioo 0 W.T ∧
    (∀ᵐ v ∂volume, v ∈ cube k S → Samples U C B β x N v) ∧
    r ≤ volume.real S

abbrev LevelHyp := ℕ → ℕ → ℝ → ℝ → ℝ → Prop
abbrev DateHyp := ℕ → ℕ → Prop

def LevelLimit (k : ℕ) (C : Format) (s : ℕ) (o : Bool) (σ : ℝ) (F : LevelHyp) : Prop :=
  ∀ {U : Ultrafilter ℕ} {N x : ℕ → ℕ} (W : Window U (size N) N x)
    {a b β : ℕ → ℝ} {B : ℕ → Finset ℂ} {A D : ℝ},
    (∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s) →
    (∀ᶠ n in (U : Filter ℕ), 0 < β n) →
    Tendsto β (U : Filter ℕ) (𝓝 0) →
    (∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n)) →
    (∀ᶠ n in (U : Filter ℕ), F (x n) (N n) (a n) (b n) (β n)) →
    Ends U N a A → Ends U N b D → W.h₀ ≤ A → A < D → D ≤ W.θ →
    LevelMass k W C B β A D (gain o σ A D)

def DateLimit (k : ℕ) (C : Format) (s : ℕ) (r : ℝ) (F : DateHyp) : Prop :=
  ∀ {U : Ultrafilter ℕ} {N x : ℕ → ℕ} (W : Window U (size N) N x)
    {β : ℕ → ℝ} {B : ℕ → Finset ℂ},
    (∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s) →
    (∀ᶠ n in (U : Filter ℕ), 0 < β n) →
    Tendsto β (U : Filter ℕ) (𝓝 0) →
    (∀ᶠ n in (U : Filter ℕ), F (x n) (N n)) →
    DateMass k W C B β r

def LevelBound (k : ℕ) (C : Format) (s : ℕ) (o : Bool) (σ τ : ℝ)
    (F : LevelHyp) (β : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ x : ℕ, 0 < x → ∀ a b, Band x N a b → F x N a b β →
    ∀ B : Finset ℂ, B.card ≤ s →
    (max (gain o σ a b - τ*N) 0)^k ≤ (levelCount k C B x N a b β : ℝ)

def DateBound (k : ℕ) (C : Format) (s : ℕ) (r τ : ℝ)
    (F : DateHyp) (β : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ x : ℕ, 0 < x → F x N →
    ∀ B : Finset ℂ, B.card ≤ s →
    (max (r - τ) 0)^k * (N:ℝ)^k ≤ (dateCount k C B x N β : ℝ)


theorem gain_pos_failure {a b : ℝ} {m N : ℕ} (hk : 0 < k)
    (fail : (m:ℝ) < (max (gain o σ a b - τ*N) 0)^k) :
    τ*N < gain o σ a b := by
  by_contra! e
  rw [max_eq_right (sub_nonpos.mpr e), zero_pow hk.ne'] at fail
  exact fail.not_ge (Nat.cast_nonneg _)

theorem uniform_level (hk : 0 < k) (hs : 1 ≤ σ) (ht : 0 < τ)
    {F : LevelHyp} {L : ℝ}
    (bd : ∀ {x N a b β}, Band x N a b → F x N a b β →
      0 < gain o σ a b → bits x ≤ L * N)
    (h : LevelLimit k C s o σ F) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀, LevelBound k C s o σ τ F β N₀ := by
  by_contra bad
  unfold LevelBound at bad
  push Not at bad
  choose N hn x hx a b hb hf B hc fail using
    fun n => bad (sequenceTolerance n) (tolerance_pos n) n
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have u : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have g : Tendsto N U atTop := (tendsto_atTop_mono hn tendsto_id).mono_left u
  have pos := fun n => gain_pos_failure hk (fail n)
  obtain ⟨W⟩ := window_exists u g (Eventually.of_forall hx) (Eventually.of_forall
    fun n => bd (hb n) (hf n) (lt_of_le_of_lt (by positivity) (pos n)))
  obtain ⟨A,D,lo,hi,left,_,right⟩ := band_ends W (Eventually.of_forall hb)
  have d := gain_lim o σ lo hi
  have le : τ ≤ gain o σ A D / Real.log 2 := by
    apply ge_of_tendsto d
    filter_upwards [W.grow_pos] with n ng
    exact (le_div_iff₀ ng).mpr (pos n).le
  have gp : 0 < gain o σ A D := by
    simpa using (lt_div_iff₀ log_two_pos).mp (ht.trans_le le)
  have ad := gain_pos_lt hs (W.h₀_nonneg.trans left) gp
  obtain ⟨S,ms,sub,ai,mass⟩ := h W (Eventually.of_forall hc)
    (Eventually.of_forall tolerance_pos) (tolerance_lim u)
    (Eventually.of_forall hb) (Eventually.of_forall hf) lo hi left ad right
  have lt : (gain o σ A D / Real.log 2 - τ)^k <
      (volume.real S / Real.log 2)^k :=
    pow_lt_pow_left₀ ((sub_lt_self _ ht).trans_le
      (div_le_div_of_nonneg_right mass log_two_pos.le)) (sub_nonneg.mpr le) hk.ne'
  obtain ⟨r,lr,rr⟩ := exists_between lt
  have good := level_lower W hk lo hi (tolerance_lim u) ms sub ai rr
  obtain ⟨n,hg,hr,hn'⟩ := (good.and ((((d.sub_const τ).pow k).eventually
    (gt_mem_nhds lr)).and W.grow_pos)).exists
  have counter := fail n
  rw [max_eq_left (sub_nonneg.mpr (pos n).le)] at counter
  have e : (gain o σ (a n) (b n) / size N n - τ)^k < r := hr
  rw [← mul_div_cancel_right₀ τ hn'.ne', ← sub_div,div_pow] at e
  exact (not_lt_of_ge ((div_le_div_of_nonneg_right counter.le
    (pow_pos hn' k).le).trans e.le)) hg

theorem uniform_date (hk : 0 < k) (ht : 0 < τ) {r L : ℝ} {F : DateHyp}
    (bd : ∀ {x N}, F x N → bits x ≤ L * N)
    (h : DateLimit k C s r F) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀, DateBound k C s r τ F β N₀ := by
  by_contra bad
  unfold DateBound at bad
  push Not at bad
  choose N hn x hx hf B hc fail using
    fun n => bad (sequenceTolerance n) (tolerance_pos n) n
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have u : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have g : Tendsto N U atTop := (tendsto_atTop_mono hn tendsto_id).mono_left u
  obtain ⟨W⟩ := window_exists u g (Eventually.of_forall hx)
    (Eventually.of_forall fun n => bd (hf n))
  obtain ⟨S,ms,sub,ai,mass⟩ := h W (Eventually.of_forall hc)
    (Eventually.of_forall tolerance_pos) (tolerance_lim u) (Eventually.of_forall hf)
  have pos : τ < r := by
    by_contra! n
    have e := fail 0
    rw [max_eq_right (sub_nonpos.mpr n),zero_pow hk.ne',zero_mul] at e
    exact e.not_ge (Nat.cast_nonneg _)
  have lt : (max (r - τ) 0)^k < volume.real S ^ k := by
    rw [max_eq_left (sub_nonneg.mpr pos.le)]
    exact pow_lt_pow_left₀ ((sub_lt_self _ ht).trans_le mass) (sub_nonneg.mpr pos.le) hk.ne'
  obtain ⟨n,hg,hp⟩ := ((date_lower W hk (tolerance_lim u) ms sub ai lt).and
    W.grow_pos).exists
  exact (fail n).not_ge ((lt_div_iff₀ (pow_pos hp k)).mp hg).le


theorem LevelBound.mono {F : LevelHyp} {β β' : ℝ} {N₀ N₀' : ℕ}
    (p : LevelBound k C s o σ τ F β N₀) (le : β' ≤ β) (nl : N₀ ≤ N₀')
    (hf : ∀ {x N a b}, F x N a b β' → F x N a b β) :
    LevelBound k C s o σ τ F β' N₀' := by
  intro N hN x hx a b band h B hb
  refine (p N (nl.trans hN) x hx a b band (hf h) B hb).trans ?_
  apply Nat.cast_le.mpr
  exact number_mono (fun v _ m => Levels.mono m (Finset.Subset.refl _) le)

theorem DateBound.mono {F : DateHyp} {r β β' : ℝ} {N₀ N₀' : ℕ}
    (p : DateBound k C s r τ F β N₀) (le : β' ≤ β) (nl : N₀ ≤ N₀') :
    DateBound k C s r τ F β' N₀' := by
  intro N hN x hx h B hb
  refine (p N (nl.trans hN) x hx h B hb).trans ?_
  apply Nat.cast_le.mpr
  exact number_mono (fun v _ m => Dates.mono m (Finset.Subset.refl _)
    (fun _ => mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)))

theorem common_tolerance {F : LevelHyp} {G : DateHyp} {r : ℝ}
    (hf : ∀ {x N a b β β'}, β' ≤ β → F x N a b β' → F x N a b β)
    (l : ∃ β : ℝ, 0 < β ∧ ∃ N₀, LevelBound k C s o σ τ F β N₀)
    (d : ∃ β : ℝ, 0 < β ∧ ∃ N₀, DateBound k C s r τ G β N₀) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀, LevelBound k C s o σ τ F β N₀ ∧
      DateBound k C s r τ G β N₀ := by
  obtain ⟨b,hb,n,hl⟩ := l
  obtain ⟨c,hc,m,hd⟩ := d
  exact ⟨min b c,lt_min hb hc,max n m,
    hl.mono (min_le_left _ _) (le_max_left _ _) (hf (min_le_left _ _)),
    hd.mono (min_le_right _ _) (le_max_right _ _)⟩

def unconditioned : LevelHyp := fun _ _ _ _ _ => True
def endpointHyp (ε : ℝ) : DateHyp := fun x N =>
  bits x ≤ (1-ε)*N ∧ ε*N ≤ bits (step^[N] x)

/-- Theorem 1.1, reduced to the two limiting mass bounds. -/
theorem shortfinite_of_limits {ε : ℝ}
    (hk : 0 < k) (ht : 0 < τ)
    (l : LevelLimit k C s false gamma unconditioned)
    (d : DateLimit k C s (ε/gamma) (endpointHyp ε)) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀,
      LevelBound k C s false gamma τ unconditioned β N₀ ∧
      DateBound k C s (ε/gamma) τ (endpointHyp ε) β N₀ :=
  common_tolerance (fun _ h => h)
    (uniform_level hk gamma_range.1.le ht (L:=2) (fun band _ pos => band.bounded pos) l)
    (uniform_date hk ht (L:=1-ε) (fun h => h.1) d)


end Finite
end Crossings
