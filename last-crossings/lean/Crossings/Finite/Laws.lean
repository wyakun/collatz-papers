module
public import Crossings.Finite.Minimax
public import Crossings.Geometry.Time
public import Crossings.Geometry.Events

/-! Assemble the geometric estimates and the limiting independence
criterion before taking the uniform finite corollaries. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry MeasureTheory
variable {k s : ℕ} {U : Ultrafilter ℕ} {C : Format}
    {N x : ℕ → ℕ} {a b β : ℕ → ℝ} {A D ε τ L κ ξ : ℝ} {B : ℕ → Finset ℂ}
    {S Q : ℝ → ℝ → Prop} {W : Window U (size N) N x}


structure LimitLaw (W : Window U (size N) N x) (S Q : ℝ → ℝ → Prop) : Prop where
  classes : TimeClasses W.T Q
  budget : Budget W.p W.T Q W.p
  link : W.Link S Q
  common : Common W S
  light : W.Light S Q
  event : ∀ {k s : ℕ}, 0 < k → ∀ {C : Format} {B : ℕ → Finset ℂ} {β : ℕ → ℝ},
    (∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s) →
    (∀ᶠ n in (U : Filter ℕ), 0 < β n) → Tendsto β (U : Filter ℕ) (𝓝 0) →
      ∃ P : Event, EventData W.T Q P ∧ ∀ v : Fin k → ℝ, (∀ i, v i ∈ Set.Icc 0 W.T) →
        P k v → Samples U C B β x N v

def Lawful : Prop := ∀ {U : Ultrafilter ℕ} {N x : ℕ → ℕ}
    (W : Window U (size N) N x), ∃ S Q, LimitLaw W S Q

theorem LimitLaw.levels (law : LimitLaw W S Q) (hk : 0 < k)
    (sizeB : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s)
    (pos : ∀ᶠ n in (U : Filter ℕ), 0 < β n) (t : Tendsto β U (𝓝 0)) :
    ∀ᵐ v ∂volume, v ∈ cube k (W.G S) → Samples U C B β x N (W.q ∘ v) := by
  obtain ⟨P,ev,p⟩ := law.event hk (C:=C) sizeB pos t
  have e := (ae_restrict_iff' (cube_measurable (W.G_measurable S) k)).mp
    (W.level_sample ev law.light k)
  exact e.mono fun v hv h => p _ (fun _ => W.q_mem _) (hv h)

theorem LimitLaw.dates (law : LimitLaw W S Q) (hk : 0 < k)
    (sizeB : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s)
    (pos : ∀ᶠ n in (U : Filter ℕ), 0 < β n) (t : Tendsto β U (𝓝 0)) :
    ∀ᵐ v ∂volume, v ∈ cube k (times W.T Q) → Samples U C B β x N v := by
  obtain ⟨P,ev,p⟩ := law.event hk (C:=C) sizeB pos t
  have e := (ae_restrict_iff' (cube_measurable law.classes.times_measurable k)).mp
    (time_sample ev law.classes k)
  exact e.mono fun v hv h => p _ (fun i => Set.Ioo_subset_Icc_self (h i).1) (hv h)

theorem LimitLaw.levelMass (law : LimitLaw W S Q) (hk : 0 < k)
    (sizeB : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s)
    (pos : ∀ᶠ n in (U : Filter ℕ), 0 < β n) (t : Tendsto β U (𝓝 0))
    {r : ℝ} (bound : r ≤ volume.real (W.G S ∩ Set.Ioo A D)) :
    LevelMass k W C B β A D r := by
  refine ⟨_,(W.G_measurable S).inter measurableSet_Ioo,
    fun _ h => ⟨h.2,h.1.1,h.1.2.2⟩,?_,bound⟩
  filter_upwards [law.levels (C:=C) hk sizeB pos t] with v hv
  exact fun h => hv (fun i => (h i).1)

theorem LimitLaw.dateMass (law : LimitLaw W S Q) (hk : 0 < k)
    (sizeB : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s)
    (pos : ∀ᶠ n in (U : Filter ℕ), 0 < β n) (t : Tendsto β U (𝓝 0))
    {r : ℝ} (bound : r ≤ volume.real (times W.T Q)) :
    DateMass k W C B β r :=
  ⟨times W.T Q,law.classes.times_measurable,times_subset _ _,
    law.dates hk sizeB pos t,bound⟩

theorem LimitLaw.minimax (law : LimitLaw W S Q) (m : Mode) (hk : 0 < k) (f : FullFormat C)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))
    (lo : Ends U N a A) (hi : Ends U N b D) (ad : A < D) :
    (∀ s : ℕ, Tendsto (m.F U k C x N a b s) (𝓝[>] 0)
      (𝓝 (m.inner U k C x N a b s))) ∧
    Tendsto (m.inner U k C x N a b) atTop
      (𝓝 ((volume.real (W.G S ∩ Set.Ioo A D) / Real.log 2)^k)) :=
  m.minimax W band lo hi hk f ad law.common (by
    intro s β B hβ t hb
    exact law.levels hk (Eventually.of_forall hb) (Eventually.of_forall hβ) t)

theorem LimitLaw.speed (law : LimitLaw W S Q) (p : 0 < κ) (t : Tendsto β U (𝓝 0))
    (word : ∀ᶠ n in (U : Filter ℕ), WordBound (x n) (N n) κ ξ (β n)) :
    W.Speed S (gamma*(1-ξ)) := by
  intro c d lt h
  obtain ⟨z,hz⟩ := law.common c d lt h
  have l := Set.left_mem_Icc.mpr lt.le
  have r := Set.right_mem_Icc.mpr lt.le
  exact crossing_speed (W.removed_subset _ (h l)) (W.removed_subset _ (h r))
    lt (hz c l) (hz d r) p t word

theorem Lawful.levels (law : Lawful) (hk : 0 < k) (C : Format) (s : ℕ) :
    LevelLimit k C s false gamma unconditioned := by
  intro U N x W a b β B A D hB hp t _ _ _ _ ha lt hd
  obtain ⟨S,Q,h⟩ := law W
  apply h.levelMass hk hB hp t
  simpa only [gain,Bool.false_eq_true,ite_false,sub_zero] using
    W.basic_gain (W.levelCost h.budget h.link) ha lt hd

theorem Lawful.dates (law : Lawful) (hk : 0 < k) (C : Format) (s : ℕ) (ε : ℝ) :
    DateLimit k C s (ε/gamma) (endpointHyp ε) := by
  intro U N x W β B hB hp t h
  obtain ⟨S,Q,z⟩ := law W
  apply z.dateMass hk hB hp t
  apply W.times_measure z.budget z.classes (full_time W)
  · apply le_of_tendsto (bit_start_lim W)
    filter_upwards [h,W.grow_pos] with n hn ng
    rw [div_le_iff₀ ng,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hn.1 log_two_pos.le
  · apply ge_of_tendsto (bit_end_lim W)
    filter_upwards [h,W.grow_pos] with n hn ng
    rw [le_div_iff₀ ng,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hn.2 log_two_pos.le

theorem Lawful.shortfinite (law : Lawful) (hk : 0 < k) (C : Format) (s : ℕ)
    (ε : ℝ) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀,
      LevelBound k C s false gamma τ unconditioned β N₀ ∧
      DateBound k C s (ε/gamma) τ (endpointHyp ε) β N₀ :=
  shortfinite_of_limits hk ht (law.levels hk C s) (law.dates hk C s ε)

theorem Lawful.speed_limit (law : Lawful) (hk : 0 < k) (C : Format) (s : ℕ)
    (L : ℝ) (p : 0 < κ) (hξ : ξ ≤ 1-1/gamma) :
    LevelLimit k C s false (gamma*(1-ξ)) (speedHyp L κ ξ) := by
  intro U N x W a b β B A D hB hp t _ word _ _ ha lt hd
  obtain ⟨S,Q,h⟩ := law W
  apply h.levelMass hk hB hp t
  simpa only [gain,Bool.false_eq_true,ite_false,sub_zero] using
    W.speed_gain (W.levelCost h.budget h.link) ha lt hd (speed_one hξ)
      (h.speed p t (word.mono fun _ w => w.2))

theorem Lawful.speed (law : Lawful) (hk : 0 < k) (C : Format) (s : ℕ)
    (L : ℝ) (p : 0 < κ) (hξ : ξ ≤ 1-1/gamma) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀, LevelBound k C s false (gamma*(1-ξ)) τ
      (speedHyp L κ ξ) β N₀ :=
  speed_bound hk hξ ht (law.speed_limit hk C s L p hξ)

theorem Lawful.full (law : Lawful) (hk : 0 < k) (C : Format) (s : ℕ)
    (L : ℝ) (p : 0 < κ) : FullLength k C s L κ :=
  speed_full hk (law.speed_limit hk C s L p le_rfl)

/-- Specialization of the time-packing bound with a vanishing
initial arithmetic charge and a strictly positive minimum. -/
theorem discounted_time {z : ℝ → ℝ} (classes : TimeClasses W.T Q)
    (budget : Budget W.p W.T Q z) (zero : z 0 = 0) (pos : 0 < W.h₀) :
    1/gamma ≤ volume.real (times W.T Q) := by
  let K := Set.Ioo 0 W.T ∩ discarded W.T Q
  have meas : MeasurableSet K := measurableSet_Ioo.inter classes.discarded_measurable
  obtain ⟨D,hD,hm,hrel⟩ := classes.discarded_cover
  have left : K ⊆ Set.Icc 0 W.T := Set.inter_subset_left.trans Set.Ioo_subset_Icc_self
  have cov : K ⊆ ⋃ i, D i := Set.inter_subset_right.trans_eq hD
  have m : Real.log 3 * volume.real K ≤ Real.log (3/2) * W.T := by
    apply le_of_pos_loss (k:=Real.log 3)
    intro ε he
    obtain ⟨M,P,hM⟩ := cover_packed W.T_nonneg left meas cov hm hrel he
    have l := budget _ _ le_rfl W.T_nonneg le_rfl pos _
      (P.mono (fun _ _ _ _ _ h => h.1))
    have g := W.gaps_le le_rfl le_rfl P
    have f : volume (covered M) ≠ ⊤ := measure_ne_top_of_subset (covered_sub M)
      (isCompact_closedCovered M).measure_lt_top.ne
    have h := le_measureReal_sdiff (μ:=volume) (s₁:=K) f
    rw [P.covered_eq_len] at h
    rw [log_rate] at g ⊢
    linarith [mul_le_mul_of_nonneg_left (h.trans hM) log_three_pos.le]
  have e := measureReal_inter_add_sdiff (s:=Set.Ioo 0 W.T) (μ:=volume)
    classes.discarded_measurable (by simp [Real.volume_Ioo])
  rw [Real.volume_real_Ioo_of_le W.T_nonneg,sub_zero] at e
  change volume.real K + volume.real (times W.T Q) = W.T at e
  rw [log_rate,full_time W,mul_one] at m
  rw [full_time W] at e ⊢
  rw [div_le_iff₀ (zero_lt_one.trans gamma_range.1)]
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  rw [one_mul,mul_assoc,gamma_log_two]
  linarith [congrArg (fun r : ℝ => Real.log 3 * r) e]

/-- A family of starts admitting the improved packing bound of §4. -/
structure DiscountLaw (F : DateHyp) : Prop where
  bound : ∃ L : ℝ, ∀ {x N}, F x N → bits x ≤ L * N
  improved : ∀ {U : Ultrafilter ℕ} {N x : ℕ → ℕ} (W : Window U (size N) N x),
    (∀ᶠ n in (U : Filter ℕ), F (x n) (N n)) →
    ∃ S Q z, LimitLaw W S Q ∧ Budget W.p W.T Q z ∧ z 0 = 0 ∧ 0 < W.h₀

def starts (F : DateHyp) : LevelHyp := fun x N a _ _ => F x N ∧ a = bitMin x N
def startWords (F : DateHyp) (κ ξ : ℝ) : LevelHyp :=
  fun x N a _ β => F x N ∧ a = bitMin x N ∧ WordBound x N κ ξ β

variable {F : DateHyp}

theorem DiscountLaw.levels (law : DiscountLaw F) (hk : 0 < k) (C : Format) (s : ℕ) :
    LevelLimit k C s true gamma (starts F) := by
  intro U N x W a b β B A D hB hp t _ start lo _ ha lt hd
  obtain ⟨S,Q,z,h,bud,zero,pos⟩ := law.improved W (start.mono fun _ f => f.1)
  have eq : A = W.h₀ := tendsto_nhds_unique_of_eventuallyEq lo (bit_min_lim W) (by
    filter_upwards [start] with n hn
    rw [hn.2])
  subst A
  apply h.levelMass hk hB hp t
  simpa only [gain,ite_true,sub_self,sub_zero] using
    W.basic_gain (W.levelCost_discount bud h.link pos zero) ha lt hd

theorem DiscountLaw.dates (law : DiscountLaw F) (hk : 0 < k) (C : Format) (s : ℕ) :
    DateLimit k C s (1/gamma) F := by
  intro U N x W β B hB hp t start
  obtain ⟨S,Q,z,h,bud,zero,pos⟩ := law.improved W start
  exact h.dateMass hk hB hp t (discounted_time h.classes bud zero pos)


theorem DiscountLaw.shortfinite (law : DiscountLaw F) (hk : 0 < k)
    (C : Format) (s : ℕ) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀,
      LevelBound k C s true gamma τ (starts F) β N₀ ∧
      DateBound k C s (1/gamma) τ F β N₀ := by
  obtain ⟨L,h⟩ := law.bound
  exact common_tolerance (fun _ hyp => hyp)
    (uniform_level hk gamma_range.1.le ht (L:=L) (fun _ start _ => h start.1)
      (law.levels hk C s))
    (uniform_date hk ht h (law.dates hk C s))

theorem DiscountLaw.speed (law : DiscountLaw F) (hk : 0 < k)
    (C : Format) (s : ℕ) (p : 0 < κ) (hξ : ξ ≤ 1-1/gamma) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀, LevelBound k C s true (gamma*(1-ξ)) τ
      (startWords F κ ξ) β N₀ := by
  obtain ⟨L,l⟩ := law.bound
  refine uniform_level hk (speed_one hξ) ht (L:=L) (fun _ h _ => l h.1) ?_
  intro U N x W a b β B A D hB hp t _ start lo _ ha lt hd
  obtain ⟨S,Q,z,h,bud,zero,pos⟩ := law.improved W (start.mono fun _ f => f.1)
  have eq : A = W.h₀ := tendsto_nhds_unique_of_eventuallyEq lo (bit_min_lim W) (by
    filter_upwards [start] with n hn
    rw [hn.2.1])
  subst A
  apply h.levelMass hk hB hp t
  simpa only [gain,ite_true,sub_self,sub_zero] using
    W.speed_gain (W.levelCost_discount bud h.link pos zero) ha lt hd (speed_one hξ)
      (h.speed p t (start.mono fun _ f => f.2.2))


end Finite
end Crossings
