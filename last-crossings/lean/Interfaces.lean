import Crossings

/-! Reading the main conclusions through the public API.

These are separate checks, adapted from an independent review of the
statements. They are not imported by the proofs. The formulas below use
parameter vectors, dates, actual affine word maps and relative closedness
directly. The last section checks the logical dependencies of each theorem.
-/

open Crossings Crossings.Geometry Crossings.Parameters Crossings.Arithmetic Crossings.External
open Filter MeasureTheory Set
open scoped Topology Classical
noncomputable section
namespace ArticleChecks
variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}
variable (st : Schlickewei)
  (np : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], NewtonPuiseux k)

section FiniteStatements
open Crossings.Finite
variable {k s : ℕ}

theorem bracket (N m j : ℕ) (x : ℕ) (β : ℝ) :
    Reaches x N (β*N) m j ↔
      ∃ i, last x N (((m:ℝ) - β*N) * Real.log 2) ≤ i ∧
        i ≤ last x N (((m:ℝ) + β*N) * Real.log 2) ∧
        j < N ∧ |(j:ℝ) - (i:ℝ)| ≤ β*N := Iff.rfl

theorem moving_tests (C : Format) (b : Fin s → ℂ) (x N : ℕ) (β : ℝ) (p : 0 ≤ β)
    (v : Fin k → ℕ) (hk : 0 < k) :
    Dates C (shared b) (shortcut x) N (fun i => β * bits (step^[i] x)) v ↔
      Function.Injective v ∧ ∀ j : Fin k → ℕ,
        (∀ i, j i < N ∧ |(j i : ℝ) - v i| ≤ β * bits (step^[v i] x)) →
        Function.Injective j ∧
        Tested C.d C.M C.P b (β*sInf (range (fun i => bits (step^[v i] x))))
          (fun i => ((step^[j i] x : ℕ) : ℂ)) ∧
        Tested C.d C.M ∅ b (β*sInf (range (fun i => bits (step^[v i] x))))
          (Sum.elim (fun i => (ps x (j i) : ℂ)) (fun i => (px x (j i) : ℂ))) := by
  obtain ⟨m,hm,hl,hl'⟩ := minimum_budget p hk (shortcut x) v
  have e : sInf (range (fun i => bits (step^[v i] x))) = m := hl.csInf_eq
  rw [e]
  exact robust_equations C b (shortcut x) (fun i => Moves N (β*bits (step^[i] x)) i)
    (fun i => β*bits (step^[i] x)) v (mul_nonneg p hm) hl'

include st np in
theorem first_vector (C : Format) (s : ℕ) {τ ε : ℝ} (hk : 0 < k) (ht : 0 < τ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℕ, 0 < x →
      ∀ b : Fin s → ℂ,
       (∀ a d, Band x N a d → (max (d/gamma-a-τ*N) 0)^k ≤
         (levelCount k C (shared b) x N a d β : ℝ)) ∧
       (bits x ≤ (1-ε)*N → (gamma-1)*ε*N ≤ bits (step^[N] x) →
         (max (ε/gamma-τ) 0)^k * (N:ℝ)^k ≤ (dateCount k C (shared b) x N β : ℝ)) := by
  obtain ⟨β,hβ,N₀,h⟩ := finite_trajectories_endpoint st np hk C s ε ht
  exact ⟨β,hβ,N₀,fun N hN x hx b => h N hN x hx (shared b) (shared_card b)⟩

theorem run_sample (N x : ℕ) :
    runs x N = (Finset.range N).filter
      (fun i => step^[i] x % 2 = 1 ∧ step^[i+1] x % 2 = 1) := by
  ext i
  simp only [mem_runs,Finset.mem_filter,Finset.mem_range,Twice,IsOdd]

theorem real_records (i N x : ℕ) :
    i ∈ records x N ↔ ∃ a : ℝ, bitMin x N ≤ a ∧ a < bits (step^[N] x) ∧ hits x N a = i :=
  mem_records.trans record_iff

theorem inner_count (m : Mode) (W : Window U (size J) J x) (k s : ℕ) (C : Format) (β : ℝ)
    {a d : ℕ → ℝ} (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (J n) (a n) (d n)) :
    Tendsto (fun n => (best s (m.count k C (x n) (J n) (a n) (d n) β) : ℝ) / (J n:ℝ)^k)
      (U : Filter ℕ) (𝓝 (m.F U k C x J a d s β)) := m.F_lim W band k s C β

/- All three limits in Theorem 6.1, with a finite minimum over actual
complex vectors. The same choice of window works in all three modes. -/

include st np in
theorem optimal_vectors (long : Tendsto J (U : Filter ℕ) atTop)
    (pos : ∀ᶠ n in (U : Filter ℕ), 0 < x n)
    {L : ℝ} (init : ∀ᶠ n in (U : Filter ℕ), bits (x n) ≤ L * J n)
    {a b : ℕ → ℝ} {α δ : ℝ}
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (J n) (a n) (b n))
    (lo : Tendsto (fun n => a n / J n) (U : Filter ℕ) (𝓝 α))
    (hi : Tendsto (fun n => b n / J n) (U : Filter ℕ) (𝓝 δ)) (ad : α < δ) :
    ∃ V : Window U (size J) J x, ∀ (m : Mode) (k : ℕ), 0 < k →
      ∀ C : Format, FullFormat C →
      ∃ (M : ℕ → ℝ → ℕ → ℕ) (F : ℕ → ℝ → ℝ) (G : ℕ → ℝ),
        (∀ s β n, IsLeast
          (range (fun v : Fin s → ℂ => m.count k C (x n) (J n) (a n) (b n) β (shared v)))
          (M s β n)) ∧
        (∀ s β, Tendsto (fun n => (M s β n : ℝ) / (J n : ℝ)^k)
          (U : Filter ℕ) (𝓝 (F s β))) ∧
        (∀ s, Tendsto (F s) (𝓝[>] 0) (𝓝 (G s))) ∧
        Tendsto G atTop
          (𝓝 ((volume.real (V.G V.RationalHit ∩ Ioo (α*Real.log 2) (δ*Real.log 2)) /
           Real.log 2)^k)) := by
  obtain ⟨V,hV⟩ := optimal_windows st np long pos init band lo hi ad
  refine ⟨V,?_⟩
  intro m k hk C hC
  exact ⟨fun s β n => best s (m.count k C (x n) (J n) (a n) (b n) β),
    m.F U k C x J a b, m.inner U k C x J a b,
    fun s β n => m.vector_min k s C (x n) (J n) (a n) (b n) β,
    fun s β => m.F_lim V band k s C β, hV m k hk C hC⟩

/- The increasing-arity limit, with arbitrary finite parameter budgets
fixed separately for each arity. The normalization is by window length. -/
include st np in
theorem arity_vectors (long : Tendsto J (U : Filter ℕ) atTop)
    (pos : ∀ᶠ n in (U : Filter ℕ), 0 < x n)
    {L : ℝ} (init : ∀ᶠ n in (U : Filter ℕ), bits (x n) ≤ L * J n)
    {a b : ℕ → ℝ} {α δ : ℝ}
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (J n) (a n) (b n))
    (lo : Tendsto (fun n => a n / J n) (U : Filter ℕ) (𝓝 α))
    (hi : Tendsto (fun n => b n / J n) (U : Filter ℕ) (𝓝 δ)) (ad : α < δ) :
    ∃ V : Window U (size J) J x, ∀ (m : Mode) (C : Format), FullFormat C →
      4 ≤ C.M → ∀ p : ℕ → ℕ,
      ∃ (M : ℕ → ℝ → ℕ → ℕ) (F : ℕ → ℝ → ℝ) (G : ℕ → ℝ),
        (∀ k β n, IsLeast
          (range (fun v : Fin (p k) → ℂ => m.count k C (x n) (J n) (a n) (b n) β (shared v)))
          (M k β n)) ∧
        (∀ k β, Tendsto (fun n => (M k β n : ℝ) / (J n : ℝ)^k)
          (U : Filter ℕ) (𝓝 (F k β))) ∧
        (∀ k, Tendsto (F k) (𝓝[>] 0) (𝓝 (G k))) ∧
        (∀ β, 0 < β → ∀ᶠ k in atTop, F k β = 0) ∧
        Tendsto (fun k => G k ^ (k:ℝ)⁻¹) atTop
          (𝓝 (volume.real (V.G V.RationalHit ∩ Ioo (α*Real.log 2) (δ*Real.log 2)) /
           Real.log 2)) := by
  obtain ⟨V,_⟩ := optimal_windows st np long pos init band lo hi ad
  have left : Ends U J a (α*Real.log 2) := by
    rw [ends_iff,mul_div_cancel_right₀ _ Geometry.log_two_pos.ne']
    exact lo
  have right : Ends U J b (δ*Real.log 2) := by
    rw [ends_iff,mul_div_cancel_right₀ _ Geometry.log_two_pos.ne']
    exact hi
  refine ⟨V,?_⟩
  intro m C f four p
  refine ⟨fun k β n => best (p k) (m.count k C (x n) (J n) (a n) (b n) β),
    fun k => m.F U k C x J a b (p k), fun k => m.inner U k C x J a b (p k),
    fun k β n => m.vector_min k (p k) C (x n) (J n) (a n) (b n) β,
    fun k β => m.F_lim V band k (p k) C β,fun k => m.inner_lim V band k (p k) C,
    m.reverse_arity V band f four p,?_⟩
  rw [V.survivors_rational]
  exact arity_limit m V band left right st np f four
    (mul_lt_mul_of_pos_right ad Geometry.log_two_pos) p

/- These tests use actual vectors and empty-list counts. In the example
the prime and the orbit are chosen before the tuple length and degree. -/
theorem positive_three (m : Mode) (C : Format) (hd : 1 ≤ C.d) (hm : 3 ≤ C.M)
    {N u : ℕ} {a b β : ℝ} (ok : Band u N a b) (hb : 0 < β)
    (enough : Real.log 3 ≤ ((k - 1 : ℕ) : ℝ) * β) (z : Fin s → ℂ) :
    m.count k C u N a b β (shared z) = 0 :=
  m.arity_zero_three hd hm ok hb enough _

open Sharp in
include st in
theorem failure_at_three (P : Finset Nat.Primes) (h₂ : two ∈ P) (h₃ : three ∈ P) :
    ∃ p : Nat.Primes, 5 ≤ p.val ∧ p ∉ P ∧
      (∀ n, start p.val n = 2^(3*n) * ((2*p.val)^(3*n) - 10)) ∧
      0 < gamma/3 - 1/2 ∧ ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
        ∃ W : Window U (size spanN) spanN (start p.val),
          W.G W.RationalHit ∩ Ioo (left p.val) (right p.val) = ∅ ∧
          ∀ (m : Mode) (d : ℕ),
            ∃ F : ℕ → ℝ → ℝ, ∀ k : ℕ, 0 < k →
              (∀ β, Tendsto (fun n =>
                (m.count k ⟨d,3,P⟩ (start p.val n) (spanN n) (lo p.val n)
                  (hi p.val n) β ∅ : ℝ) / (spanN n:ℝ)^k)
                    (U : Filter ℕ) (𝓝 (F k β))) ∧
              Tendsto (F k) (𝓝[>] 0) (𝓝 ((gamma/3-1/2)^k)) := by
  have tab : corePrimes ⊆ P := by
    intro q h
    simp only [corePrimes,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  obtain ⟨p,hp,out,_,_,pos,_,fam⟩ := three_term_counterexample st P tab
  refine ⟨p,hp,out,fun _ => rfl,pos,?_⟩
  intro U co
  obtain ⟨_,_,W,empty,all⟩ := fam U co
  refine ⟨W,empty,?_⟩
  intro m d
  let C : Format := ⟨d,3,P⟩
  have bd : ∀ᶠ n in (U : Filter ℕ), Band (start p.val n) (spanN n)
      (lo p.val n) (hi p.val n) := co (band_eventually hp)
  refine ⟨fun k => m.F U k C (start p.val) spanN (lo p.val) (hi p.val) 0,?_⟩
  intro k hk
  constructor
  · intro β
    apply (m.F_lim W bd k 0 C β).congr'
    filter_upwards with n
    obtain ⟨B,hB,e⟩ := best_attained 0
      (m.count k C (start p.val n) (spanN n) (lo p.val n) (hi p.val n) β)
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)] at e
    rw [Mode.rate,← e]
  · have h := m.inner_lim W bd k 0 C
    rw [show m.inner U k C (start p.val) spanN (lo p.val) (hi p.val) 0 = width^k
      from (all m d 3 le_rfl).1 k hk] at h
    exact h

open Sharp in
include st np in
theorem four_exactly (co : (U : Filter ℕ) ≤ atTop)
    (m : Mode) (C : Format) (hd : 1 ≤ C.d) (h₂ : two ∈ C.P) (h₃ : three ∈ C.P) :
    (∀ (x N : ℕ → ℕ) (a b : ℕ → ℝ) (A D : ℝ) (W : Window U (size N) N x),
      (∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n)) →
      Ends U N a A → Ends U N b D → A < D →
      Tendsto (fun k : ℕ => (m.inner U k C x N a b 0) ^ (k:ℝ)⁻¹) atTop
        (𝓝 (volume.real (W.G W.RationalHit ∩ Ioo A D) / Real.log 2))) ↔ 4 ≤ C.M := by
  apply recovery_iff st np co m C hd
  intro q h
  simp only [corePrimes,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl <;> assumption

-- The contrast on the very same windows, with zero and one parameters.
open Sharp in
include st in
theorem one_parameter_contrast (co : (U : Filter ℕ) ≤ atTop)
    (p : Nat.Primes) (hp : 5 ≤ p.val) (P : Finset Nat.Primes) (tab : corePrimes ⊆ P)
    (outside : p ∉ P) (m : Mode) (d : ℕ) (hd : 0 < d) (hk : 0 < k) :
    m.inner U k ⟨d,3,P⟩ (start p.val) spanN (lo p.val) (hi p.val) 0 =
      (gamma/3-1/2)^k ∧
    m.inner U k ⟨d,3,P⟩ (start p.val) spanN (lo p.val) (hi p.val) 1 = 0 := by
  have f : FullFormat ⟨d,3,P⟩ :=
    ⟨hd,le_rfl,tab (by simp [corePrimes] : two ∈ corePrimes),
      tab (by simp [corePrimes] : three ∈ corePrimes)⟩
  exact ⟨three_term_count st co hp ⟨d,3,P⟩ le_rfl tab outside m k hk,
    one_parameter_zero co hp m f hk⟩

end FiniteStatements

section ArithmeticStatements

theorem small_rationals (s : Scale U) (a : ℕ → ℚ) :
    seq U a ∈ s.small ↔ Tendsto (fun n =>
      Real.log ((max (a n).num.natAbs (a n).den : ℕ) : ℝ) / s.H n)
      (U : Filter ℕ) (𝓝 0) := s.mem_small a

theorem arbitrary_prime_power (s : Scale U) (p : Nat.Primes) (a : ℕ → ℤ) :
    seq U (fun n => ((p.val : ℕ) : ℚ) ^ a n) ∈ s.wideAll := by
  exact Subfield.subset_closure (Or.inr ⟨{p},pure_pwr _ (by simp : p ∈ ({p} : Finset Pr)) a⟩)

include st np in
theorem actual_gap (s : Scale U) (E : IntermediateField s.B s.L) [FiniteDimensional s.B E] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ E, s.e z = 0 → s.e z⁻¹ < δ → z ∈ s.B := s.gap st np E

end ArithmeticStatements

section GeometryStatements
variable (W : Window U H J x) {k : ℕ} (b : Set (A U))

theorem word_map (c d : ℝ) :
    W.RationalHit c d ↔
      ∃ a b : ℕ → ℚ,
        Tendsto (fun n => ratHeight (a n) / H n) (U : Filter ℕ) (𝓝 0) ∧
        Tendsto (fun n => ratHeight (b n) / H n) (U : Filter ℕ) (𝓝 0) ∧
        ∀ᶠ n in (U : Filter ℕ),
          let y := step^[W.I c n] (x n)
          let r := W.I d n - W.I c n
          Finite.px y r * b n = a n + Finite.ps y r := Iff.rfl

theorem actual_state (i : ℕ → ℕ) (hi : ∀ᶠ n in (U : Filter ℕ), i n ≤ J n) :
    W.embed (W.N i) = seq U (fun n => ((step^[i n] (x n) : ℕ) : ℂ)) := by
  change inc U (seq U (fun n => ((step^[min (i n) (J n)] (x n) : ℕ) : ℚ))) = _
  rw [inc_seq]
  apply seq_eq.mpr
  filter_upwards [hi] with n hn
  simp [min_eq_left hn]

include st np in
theorem independent_actual (hb : b.Countable)
    (μ : Fin k → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] [∀ i, NoAtoms (μ i)] :
    ∀ᵐ v : Fin k → ℝ ∂Measure.pi μ, (∀ i, v i ∈ W.G W.RationalHit) →
      ∀ j : Fin k → ℕ → ℕ,
        (∀ i, W.RobustDate (v i) (j i)) →
        AlgebraicIndependent (enlarge (wideC W.scale) b) (fun i => W.embed (W.N (j i))) ∧
        AlgebraicIndependent (enlarge (tiny W.scale) b)
          (Sum.elim (fun i => W.embed (W.S (j i))) (fun i => W.embed (W.X (j i)))) := by
  have t := (W.rational_crossings st np b hb).1
  filter_upwards [t.diffuse k μ] with v hv
  intro h j hj
  exact hv h j (fun i => (t.stable _ (h i) _).mp (hj i))

include st np in
theorem independent_crossing_dates (hb : b.Countable)
    (μ : Fin k → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] [∀ i, NoAtoms (μ i)] :
    ∀ᵐ v : Fin k → ℝ ∂Measure.pi μ, (∀ i, v i ∈ W.G W.RationalHit) →
      W.StateAI b (W.I ∘ v) ∧ W.PairAI b (W.I ∘ v) := by
  have t := (W.rational_crossings st np b hb).1
  filter_upwards [t.diffuse k μ] with v hv
  intro h
  exact hv h _ (fun i => ⟨W.at_I _,W.I_lim _⟩)

theorem independent_obstruction {c d : ℝ} (lt : c < d)
    (h : Icc c d ⊆ W.removed W.RationalHit) :
    ¬ W.StateAI b ![W.I c,W.I d] ∧ ¬ W.PairAI b ![W.I c,W.I d] := by
  rw [W.removed_rational] at h
  exact W.removed_dependent b lt h

/-- Maximality from just the two actual last crossings, with no parameters. -/
theorem pair_maximal_at_two (E : Set ℝ) (sub : E ⊆ W.band) (meas : MeasurableSet E) :
    ((∀ (μ : Fin 2 → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] [∀ i, NoAtoms (μ i)],
        ∀ᵐ v ∂Measure.pi μ, (∀ i, v i ∈ E) →
          W.StateAI ∅ (W.I ∘ v) ∧ W.PairAI ∅ (W.I ∘ v)) →
      (E \ W.G W.RationalHit).Countable) ∧
    ((∀ᵐ v ∂volume.restrict {v : Fin 2 → ℝ | ∀ i, v i ∈ E},
        W.StateAI ∅ (W.I ∘ v) ∧ W.PairAI ∅ (W.I ∘ v)) →
      volume (E \ W.G W.RationalHit) = 0) := by
  have lift (v : Fin 2 → ℝ) (h : W.StateAI ∅ (W.I ∘ v) ∧ W.PairAI ∅ (W.I ∘ v)) :
      W.EitherAtSome ∅ 2 (W.q ∘ v) :=
    ⟨W.I ∘ v, fun _ => ⟨W.at_I _,W.I_lim _⟩, Or.inl h.1⟩
  obtain ⟨atom,leb⟩ := W.pair_maximal ∅ E sub meas
  exact ⟨fun h => atom fun μ _ _ => (h μ).mono fun v ok mem => lift v (ok mem),
         fun h => leb (h.mono lift)⟩

end GeometryStatements

section PrescriptionStatements
open Crossings.PrescriptionBridge

theorem relative_realization {l m : ℕ} (hl : 0 < l) (hm : 1/gamma < (m:ℝ)/l)
    (hml : (m:ℝ)/l < 1) (F : Set ℝ) (hF : F ⊆ Ioo 0 1)
    (rel : IsClosed ((Subtype.val : Ioo (0:ℝ) 1 → ℝ) ⁻¹' F)) :
    ∃ x : ℕ → ℕ,
      (∀ n i, i ≤ l*4^n → |bits (step^[i] (x n)) - ((l*4^n:ℕ) + velocity l m*i)| ≤ 2*l+2) ∧
      ∀ U : Ultrafilter ℕ, (∀ n, U ≠ pure n) →
        ∃ W : Window U (Finite.size (duration l)) (duration l) x,
          W.G W.RationalHit = level l m '' F := by
  obtain ⟨x,r,_,u⟩ := construction l m hl hm hml hF rel
  refine ⟨x,r.profile,?_⟩
  intro U hU
  obtain ⟨W,e,_⟩ := u U hU
  exact ⟨W,W.survivors_rational.trans e.survives⟩

end PrescriptionStatements

#print axioms bracket
#print axioms moving_tests
#print axioms first_vector
#print axioms run_sample
#print axioms real_records
#print axioms inner_count
#print axioms optimal_vectors
#print axioms arity_vectors
#print axioms positive_three
#print axioms failure_at_three
#print axioms four_exactly
#print axioms one_parameter_contrast
#print axioms small_rationals
#print axioms arbitrary_prime_power
#print axioms actual_gap
#print axioms word_map
#print axioms actual_state
#print axioms independent_actual
#print axioms independent_crossing_dates
#print axioms independent_obstruction
#print axioms pair_maximal_at_two
#print axioms relative_realization

end ArticleChecks
