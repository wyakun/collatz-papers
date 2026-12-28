module
public import Crossings.Finite.Examples
public import Crossings.Applications.Dependence

/-! Sharpness at zero slack in Corollary 4.4. The observations at every
single time are dependent, including for all choices of representing dates. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Boundary
open Function Filter Set MeasureTheory Arithmetic External Parameters
open scoped Topology

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ}

def start (N : ℕ → ℕ) (n : ℕ) : ℕ := 2^(N n)-1

abbrev OddWindow (U : Ultrafilter ℕ) (N : ℕ → ℕ) :=
  Window U (Finite.size N) N (start N)

theorem endpoint (N : ℕ → ℕ) (n : ℕ) : Finite.endpointHyp 0 (start N n) (N n) := by
  constructor
  · simp [start,Finite.pow_two_bits]
  · simpa only [zero_mul] using Finite.bits_nonneg (step^[N n] (start N n))

theorem exists_window (inf : (U : Filter ℕ) ≤ atTop)
    (g : Tendsto N (U : Filter ℕ) atTop) : Nonempty (OddWindow U N) := by
  apply Finite.window_exists inf g _ (L:=1)
  · exact Eventually.of_forall fun n => by simp [start,Finite.pow_two_bits]
  · filter_upwards [g.eventually (eventually_gt_atTop 0)] with n hn
    have h : 1 < (2:ℕ)^(N n) := one_lt_pow₀ (by decide) hn.ne'
    exact Nat.sub_pos_of_lt h

theorem all_odd {i L : ℕ} (hi : i ≤ L) : ones (word i (2^L-1)) = i := by
  have e (j : Fin i) : (word i (2^L-1) j).val = 1 :=
    Finite.odd_prefix_step (j.isLt.trans_le hi)
  simp [ones,e]

theorem relation {i L : ℕ} (hi : i ≤ L) :
    Finite.ps (2^L-1) i = 1 - Finite.px (2^L-1) i := by
  let x := 2^L-1
  have y : (step^[i] x:ℚ) + 1 = 2^(L-i) * 3^i := by
    exact_mod_cast Finite.odd_prefix hi
  have z : (x:ℚ) + 1 = 2^L := by
    exact_mod_cast (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity) : 1 ≤ (2:ℕ)^L))
  have e : Finite.px x i * ((step^[i] x:ℚ) + 1) = (x:ℚ) + 1 := by
    have count : ones (word i x) = i := all_odd hi
    rw [y,z,Finite.px,count,← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _
      (by positivity : (3:ℚ)^i ≠ 0),← pow_add,Nat.add_sub_of_le hi]
  rw [Finite.ps]
  unfold x at e
  linarith

variable (W : OddWindow U N)

theorem affine (i : ℕ → ℕ) : W.S i = 1 - W.X i := by
  apply Subtype.ext
  apply (seq_eq (f:=fun n => Finite.ps (start N n) (min (i n) (N n)))
    (g:=fun n => 1 - Finite.px (start N n) (min (i n) (N n)))).mpr
  exact Eventually.of_forall fun _ => relation (min_le_right _ _)

theorem pure_state (i : ℕ → ℕ) : Pure corePrimes (W.N i + 1).val := by
  let j := fun n => min (i n) (N n)
  have a := pure_pwr U (p:=two) (P:=corePrimes) (by simp [corePrimes])
    (fun n => ((N n - j n:ℕ):ℤ))
  have b := pure_pwr U (p:=three) (P:=corePrimes) (by simp [corePrimes])
    (fun n => (j n:ℤ))
  have e : (W.N i + 1).val =
      pwr U two (fun n => ((N n - j n:ℕ):ℤ)) * pwr U three (fun n => (j n:ℤ)) := by
    apply (seq_eq (f := fun n => (step^[j n] (start N n):ℚ) + 1)
      (g := fun n => powRat two ((N n - j n : ℕ):ℤ) * powRat three (j n:ℤ))).mpr
    filter_upwards with n
    simp only [powRat,two,three,zpow_natCast,Nat.cast_ofNat]
    exact_mod_cast Finite.odd_prefix (show j n ≤ N n from min_le_right _ _)
  rw [e]
  exact a.mul b

theorem state_mem (i : ℕ → ℕ) : W.N i ∈ W.scale.B := by
  exact (add_sub_cancel_right (W.N i) 1) ▸
    W.scale.B.sub_mem (W.scale.B_pure (pure_state W i)) W.scale.B.one_mem

variable (b : Set (A U))

theorem dependent {k : ℕ} (hk : 0 < k) (j : Fin k → ℕ → ℕ) :
    ¬ W.StateAI b j ∧ ¬ W.PairAI b j := by
  let y : Fin k := ⟨0,hk⟩
  constructor
  · intro ai
    have h : W.embed (W.N (j y)) ∈ W.stateField b := base _ _ (W.embed_base (state_mem W _))
    exact ai.transcendental y (isAlgebraic_algebraMap (A:=A U)
      (⟨W.embed (W.N (j y)),h⟩ : W.stateField b))
  · intro ai
    let a : Fin k ⊕ Fin k → A U := Sum.elim (fun _ => -1) (fun _ => 1)
    let c : Fin k ⊕ Fin k → A U := Sum.elim (fun _ => 1) (fun _ => 0)
    have ha : ∀ i, a i ∈ W.smallField b := by rintro (i|i) <;> simp [a]
    have hc : ∀ i, c i ∈ W.smallField b := by rintro (i|i) <;> simp [c]
    have nz : ∀ i, a i ≠ 0 := by rintro (i|i) <;> simp [a]
    have inj := (Window.affine ai ha hc nz).injective
    have bad : Sum.inl y = Sum.inr y := by
      apply inj
      simp [a,c,affine W]
    contradiction

theorem no_time (t : ℝ) (ht : t ∈ Icc 0 1) : ¬ W.Both b 1 (fun _ => t) := by
  intro h
  have hd : W.Dates (fun _ : Fin 1 => t) (fun _ => W.date t) :=
    fun _ => ⟨W.at_date t,W.date_lim (by rw [Finite.full_time W]; exact ht)⟩
  exact (dependent W b (by decide : 0 < 1) _).1 (h _ hd).1

theorem no_cantor (K : Set ℝ) (sub : K ⊆ Ioo 0 1) (cantor : IsCantor K) :
    ¬ AllDistinct K id (W.Both b) := by
  obtain ⟨e⟩ := cantor
  let y := e (fun _ => false)
  intro h
  exact no_time W b y.val (Ioo_subset_Icc_self (sub y.property))
    (h 1 (fun _ => y.val) (fun _ => y.property) (fun _ _ _ => Subsingleton.elim _ _))

theorem no_time_result : ¬ W.TimeCrossings W.BClass (W.Both b) 0 := by
  intro h
  obtain ⟨K,sub,cantor,s⟩ := h.cantor
  exact no_cantor W b K (sub.trans h.inside) cantor s

theorem profile {t : ℝ} (ht : t ∈ Icc 0 1) :
    W.p t = (1 + (gamma-1)*t)*Real.log 2 := by
  have date : W.scale.Rate (fun n => (W.date t n:ℝ)) t :=
    W.date_lim (by rw [Finite.full_time W]; exact ht)
  have e := (W.scale.rate_self.add (date.mul (gamma-1))).mul (Real.log 2)
  rw [mul_comm]
  apply tendsto_nhds_unique (W.p_date t)
  exact e.congr (y:=fun n => Geometry.ht (start N n) (W.date t n))
    (Eventually.of_forall fun n => by
      dsimp only
      rw [ht_eq_bits,mul_comm (Real.log 2)]
      exact congrArg (· * Real.log 2) (Finite.odd_prefix_height (W.date_le t n)).symm)

theorem one_class (t u : ℝ) : W.BClass t u := by
  rw [Window.BClass,affine,affine]
  exact W.scale.B.sub_mem (W.scale.B.sub_mem W.scale.B.one_mem (W.X_B _))
    (W.scale.B.sub_mem W.scale.B.one_mem (W.X_B _))

theorem no_times : times W.T W.BClass = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨ht,h⟩
  apply h
  refine ⟨Ioo_subset_Icc_self ht,?_⟩
  have e : timeClass W.T W.BClass t = Icc 0 W.T :=
    Set.ext fun u => ⟨fun g => g.1,fun g => ⟨g,one_class W t u⟩⟩
  rw [e,Finite.full_time W]
  simp

theorem all_shadow (c d : ℝ) : W.Shadow c d := by
  refine ⟨1,-1,-1,?_,?_⟩ <;> rw [affine] <;>
    change 1 - _ = 1 + _ * (-1:W.scale.L) <;> ring

theorem no_levels : W.G W.Shadow = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro h ⟨hh,s,_⟩
  obtain ⟨a,ha,ah⟩ := exists_between hh.1
  obtain ⟨b,hb,bt⟩ := exists_between hh.2
  exact s ⟨a,b,⟨ha,ah.trans hh.2⟩,⟨hh.1.trans hb,bt⟩,⟨ah,hb⟩,all_shadow W a b⟩

/-- At ε = 0 the two endpoint inequalities hold identically, but no Cantor
set can realize the conclusion, even with no parameters adjoined. -/
theorem zero_slack (inf : (U : Filter ℕ) ≤ atTop)
    (g : Tendsto N (U : Filter ℕ) atTop) :
    (∀ n, Finite.endpointHyp 0 (start N n) (N n)) ∧
      ∃ V : OddWindow U N, V.T = 1 ∧
        (∀ t ∈ Icc (0:ℝ) 1, V.p t = (1 + (gamma-1)*t)*Real.log 2) ∧
        V.G V.Shadow = ∅ ∧ times V.T V.BClass = ∅ ∧
        ∀ b : Set (A U),
          (∀ k, 0 < k → ∀ v, ¬ V.EitherAtSome b k v) ∧
          (∀ K ⊆ Ioo (0:ℝ) 1, IsCantor K → ¬ AllDistinct K id (V.Both b)) ∧
          ¬ V.TimeCrossings V.BClass (V.Both b) 0 := by
  obtain ⟨V⟩ := exists_window inf g
  refine ⟨endpoint N,V,Finite.full_time V,fun _ => profile V,no_levels V,no_times V,
    fun y => ⟨?_,no_cantor V y,no_time_result V y⟩⟩
  rintro k hk _ ⟨j,_,h⟩
  exact not_or.mpr (dependent V y hk j) h

end Crossings.Geometry.Boundary
