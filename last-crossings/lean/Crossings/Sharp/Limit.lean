module
public import Crossings.Sharp.Sampling
public import Crossings.Sharp.Count
public import Crossings.Applications.Arity

/-! Optimality of the number of terms for recovery without parameters.
The example works for all degrees and all arities on the same sequence
of windows. Only the converse (sufficiency of four terms) uses Puiseux. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Filter Set Geometry Arithmetic MeasureTheory Crossings.Finite External
open scoped Classical Topology

variable {U : Ultrafilter ℕ} {p : Pr}

/-- Assemble a window directly from its positive integer starting states. -/
def periodicWindow (co : (U : Filter ℕ) ≤ atTop) (hp : 5 ≤ p.val) :
    Window U (size spanN) spanN (start p.val) where
  cofinal := co
  pos := co ((eventually_gt_atTop 0).mono fun _ hn => start_pos hp hn)
  grow := size_tendsto.mono_left co
  T := 1
  duration := by
    apply tendsto_const_nhds.congr'
    filter_upwards [co (eventually_gt_atTop 0)] with n hn
    exact (div_self (by unfold size spanN half; positivity : size spanN n ≠ 0)).symm
  p₀ := left p.val + Real.log 2 / 2
  initial := (initial_tendsto hp).mono_left co

theorem outside_prime (P : Finset Pr) : ∃ p : Pr, 5 ≤ p.val ∧ p ∉ P := by
  obtain ⟨r,gt,pr⟩ := Nat.exists_infinite_primes (P.sup Subtype.val + 5)
  refine ⟨⟨r,pr⟩,by dsimp; omega,fun h => ?_⟩
  have b : r ≤ P.sup Subtype.val := Finset.le_sup (f:=Subtype.val) h
  omega

theorem width_eq (p : ℕ) : (right p - left p) / Real.log 2 = width := by
  rw [right,add_sub_cancel_left,mul_div_cancel_right₀ _ log_two_pos.ne']

/-- Full width in every positive arity for this family. -/
theorem three_term_count (input : Schlickewei) (co : (U : Filter ℕ) ≤ atTop)
    (hp : 5 ≤ p.val) (C : Format) (hm : C.M ≤ 3)
    (tab : corePrimes ⊆ C.P) (out : p ∉ C.P)
    (mode : Mode) (k : ℕ) (hk : 0 < k) :
    mode.inner U k C (start p.val) spanN (lo p.val) (hi p.val) 0 = width^k := by
  let W := periodicWindow co hp
  rw [← width_eq p.val]
  apply inner_eq_width mode W (co (band_eventually hp)) ((lo_tendsto hp).mono_left co)
    ((hi_tendsto hp).mono_left co) (left_lt_right p.val) hk
  intro β tb
  filter_upwards [typical_ae W hp k] with v hv
  exact fun m => typical_pass W input hp C hm tab out tb (hv m) m

/-- Theorem 6.6. Fix the prime table before choosing the prime and the
windows. The prime tables, dates and height cutoffs are the ones
used by the three actual counting functions of Theorem 6.1. -/
theorem three_term_counterexample (input : Schlickewei)
    (P : Finset Pr) (tab : corePrimes ⊆ P) :
    ∃ p : Pr, 5 ≤ p.val ∧ p ∉ P ∧
      Tendsto spanN atTop atTop ∧
      (∀ n, 0 < n → 0 < start p.val n ∧
        bits (start p.val n) ≤ ((left p.val + Real.log 2 / 2) / Real.log 2) * spanN n ∧
        Band (start p.val n) (spanN n) (lo p.val n) (hi p.val n)) ∧
      0 < width ∧ (right p.val - left p.val) / Real.log 2 = width ∧
      ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
        Ends U spanN (lo p.val) (left p.val) ∧ Ends U spanN (hi p.val) (right p.val) ∧
        ∃ W : Window U (size spanN) spanN (start p.val),
          W.G W.RationalHit ∩ Ioo (left p.val) (right p.val) = ∅ ∧
          ∀ (mode : Mode) (d M : ℕ), M ≤ 3 →
            let C : Format := ⟨d,M,P⟩
            (∀ k : ℕ, 0 < k →
              mode.inner U k C (start p.val) spanN (lo p.val) (hi p.val) 0 = width^k) ∧
            Tendsto (fun k : ℕ =>
              (mode.inner U k C (start p.val) spanN (lo p.val) (hi p.val) 0) ^ (k:ℝ)⁻¹)
              atTop (𝓝 width) := by
  obtain ⟨p,hp,out⟩ := outside_prime P
  refine ⟨p,hp,out,spanN_tendsto,
    fun n hn => ⟨start_pos hp hn,start_bound hp hn,valid_band hp hn⟩,
    width_pos,width_eq _,?_⟩
  intro U co
  let W := periodicWindow co hp
  refine ⟨(lo_tendsto hp).mono_left co,(hi_tendsto hp).mono_left co,
    W,no_survivors W hp,?_⟩
  intro mode d M hm
  have eq := three_term_count input co hp ⟨d,M,P⟩ hm tab out mode
  exact ⟨eq,arity_of_inner_eq mode width_pos.le eq⟩

/-- The parameter-free arity formula, quantified over all windows.
A and D are measured in natural logarithms. -/
def Recovers (U : Ultrafilter ℕ) (mode : Mode) (C : Format) : Prop :=
  ∀ (x N : ℕ → ℕ) (a b : ℕ → ℝ) (A D : ℝ) (W : Window U (size N) N x),
    (∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n)) →
    Ends U N a A → Ends U N b D → A < D →
    Tendsto (fun k : ℕ => (mode.inner U k C x N a b 0) ^ (k:ℝ)⁻¹) atTop
      (𝓝 (volume.real (W.G W.RationalHit ∩ Ioo A D) / Real.log 2))

/-- Failure below four needs only the rational Subspace Theorem. -/
theorem necessary (input : Schlickewei) (co : (U : Filter ℕ) ≤ atTop)
    (mode : Mode) (C : Format) (tab : corePrimes ⊆ C.P)
    (recover : Recovers U mode C) : 4 ≤ C.M := by
  by_contra! lt
  obtain ⟨p,hp,out⟩ := outside_prime C.P
  let W := periodicWindow co hp
  have h := recover _ _ _ _ _ _ W (co (band_eventually hp))
    ((lo_tendsto hp).mono_left co) ((hi_tendsto hp).mono_left co) (left_lt_right p.val)
  rw [no_survivors W hp,measureReal_empty,zero_div] at h
  exact width_pos.ne (tendsto_nhds_unique h (arity_of_inner_eq mode width_pos.le
    (three_term_count input co hp C (by omega) tab out mode)))

/-- The sharp threshold, for each of the three counting conventions. -/
theorem recovery_iff (input : Schlickewei)
    (np : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K], NewtonPuiseux K)
    (co : (U : Filter ℕ) ≤ atTop) (mode : Mode) (C : Format)
    (hd : 0 < C.d) (tab : corePrimes ⊆ C.P) :
    Recovers U mode C ↔ 4 ≤ C.M := by
  refine ⟨necessary input co mode C tab,?_⟩
  intro four x N a b A D W band l r ad
  have f : FullFormat C := ⟨hd,by omega,tab (by simp [corePrimes] : two ∈ corePrimes),
    tab (by simp [corePrimes] : three ∈ corePrimes)⟩
  rw [W.survivors_rational]
  exact arity_limit mode W band l r input np f four ad (fun _ => 0)

private theorem odd_phase {x i N : ℕ} (hi : i < N) (odd : step^[i] x % 2 = 1)
    (y : ℕ) (r : ℚ) (e : px x i * ((step^[i] x : ℚ) - r) = (2:ℚ)^N * y) : r ≠ -10 := by
  rintro rfl
  obtain ⟨l,h⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  rw [px,h,pow_add,pow_succ,sub_neg_eq_add] at e
  have a : (step^[i] x : ℚ) + 10 = 2 * (2^l * (y:ℚ) * 3^ones (word i x)) := by
    field_simp at e
    linear_combination e
  have b : step^[i] x + 10 = 2 * (2^l * y * 3^ones (word i x)) := by exact_mod_cast a
  omega

/-- With one parameter the same family already has zero count in
each finite window once the coefficient cap permits both odd phases. -/
theorem one_parameter_finite {a n k : ℕ} (ha : 5 ≤ a) (hn : 0 < n) (hk : 0 < k)
    (mode : Mode) {C : Format} (f : FullFormat C) {β : ℝ} (hb : 0 ≤ β)
    (budget : Real.log 7 ≤ β * spanN n) :
    mode.count k C (start a n) (spanN n) (lo a n) (hi a n) β
      {(((2:ℚ)^(spanN n) * (a:ℚ)^(half n) : ℚ):ℂ)} = 0 := by
  let z := (2:ℚ)^(spanN n) * (a:ℚ)^(half n)
  have ok := valid_band ha hn
  have all : blocked (start a n) (spanN n) (lo a n) (hi a n) β {(z:ℂ)} =
      levels (lo a n) (hi a n) := by
    apply Finset.filter_true_of_mem
    intro m hm
    have am := (mem_levels.mp hm).1
    have spec := hits_spec (ok.1.trans am.le)
    let i := hits (start a n) (spanN n) m
    have late : half n ≤ i := spec.2 ⟨by unfold spanN; omega,am.le⟩
    obtain ⟨r,hr,e⟩ := suffix a n i ha hn late spec.1.1
    refine ⟨z,Finset.mem_singleton_self _,?_⟩
    have eq : along (start a n) (-z) i = r := by
      have dv : z / px (start a n) i = (step^[i] (start a n) : ℚ) - r := by
        rw [div_eq_iff (px_ne _ _),mul_comm]
        exact e.symm
      rw [along_eq,neg_div,dv]
      ring
    change ratHeight (along (start a n) (-z) i) ≤ _
    rw [eq]
    apply le_trans _ budget
    rcases hr with rfl|rfl|rfl
    · have hu := (mem_levels.mp hm).2.trans_le ok.2.2
      have before : i < spanN n := hits_lt (ok.1.trans am.le) hu
      have odd : step^[i] (start a n) % 2 = 1 := hits_odd (ok.1.trans am.le) hu
      exact (odd_phase before odd (a^half n) _ (by simpa only [Nat.cast_pow] using e) rfl).elim
    · rw [ht_neg, show ratHeight 5 = Real.log 5 by simpa using ht_nat 5]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · simpa using (ht_nat 7).le
  apply Nat.eq_zero_of_le_zero
  apply (mode.sandwich k C {(z:ℂ)} ok hb).2.trans
  apply (exactCount_le_unblocked k f _ _ _ _ _ _).trans
  simp [all,hk.ne']

/-- The single-parameter limiting count vanishes without either
external input. This direction does not require a prime outside the table. -/
theorem one_parameter_zero (co : (U : Filter ℕ) ≤ atTop)
    (hp : 5 ≤ p.val) (mode : Mode) {C : Format} (f : FullFormat C)
    {k : ℕ} (hk : 0 < k) :
    mode.inner U k C (start p.val) spanN (lo p.val) (hi p.val) 1 = 0 := by
  let W := periodicWindow co hp
  have ok := co (band_eventually hp)
  apply tendsto_nhds_unique (mode.inner_lim W ok k 1 C)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with β hb
  have pos : 0 < β := hb
  symm
  apply tendsto_nhds_unique (mode.F_lim W ok k 1 C β)
  apply tendsto_const_nhds.congr'
  filter_upwards [co (eventually_gt_atTop 0),
    W.grow.eventually (eventually_ge_atTop (Real.log 7 / β))] with n hn h
  have cap : Real.log 7 ≤ β * spanN n := (div_le_iff₀' pos).mp h
  have b := one_parameter_finite hp hn hk mode f pos.le cap
  have e : best 1 (mode.count k C (start p.val n) (spanN n) (lo p.val n) (hi p.val n) β) = 0 :=
    Nat.eq_zero_of_le_zero ((best_le _ (Finset.card_singleton _).le).trans b.le)
  simp [Mode.rate,e]

end Crossings.Sharp
