module
public import Crossings.Orbit.Shift
public import Crossings.Orbit.Shadow
public import Crossings.Geometry.Crossing

/-! Equivalences with the original window, cut and word formulations. -/
@[expose] public section
noncomputable section
namespace Crossings.Geometry.Window
open Filter Set Arithmetic External Real Function
open scoped Topology

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ} (W : Window U H J x)
variable {i j : ℕ → ℕ} {t u : ℝ}

/-- Exactly the two O(H) conditions on step count and initial height
are needed for the existence of normalized profile data. -/
theorem exists_iff (s : Scale U) :
    Nonempty (Window U s.H J x) ↔
      (∀ᶠ n in (U : Filter ℕ), 0 < x n) ∧
      s.Bdd (fun n => (J n:ℝ)) ∧ s.Bdd (fun n => log ((x n:ℝ)+1)) := by
  constructor
  · rintro ⟨V⟩
    have t : s.Rate (fun n => (J n:ℝ)) V.T := V.duration
    have a : s.Rate (fun n => log ((x n:ℝ)+1)) V.p₀ := V.initial
    exact ⟨V.pos,t.bdd,a.bdd⟩
  · rintro ⟨p,d,b⟩
    exact ⟨⟨s.cofinal,s.large,p,_,d.rate (Eventually.of_forall fun _ => Nat.cast_nonneg _),
      _,b.rate (Eventually.of_forall fun _ => log_nonneg (by simp))⟩⟩

/-- The time relation is the same at every choice of origin and of
representatives for the two endpoints. -/
theorem class_origin (o : ℕ → ℕ) (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j u) :
    W.BClass t u ↔ W.D o j - W.D o i ∈ W.scale.B := by
  have e : W.X o * (W.D o j - W.D o i) = W.S j - W.S i := by
    rw [mul_sub,W.D_mul,W.D_mul]
    ring
  rw [W.BClass_iff hi hj li lj,← e]
  constructor
  · intro h
    simpa only [mul_div_cancel_left₀ _ (W.X_ne o)] using W.scale.B.div_mem h (W.X_B o)
  · exact W.scale.B.mul_mem (W.X_B _)

/-- Explicit affine changes of representative for both observations.
The same nonzero scalar is used in both identities. -/
theorem same_word_change (hi : Within U J i) (hj : Within U J j)
    (li : Lim U H i t) (lj : Lim U H j t) :
    ∃ a b : W.scale.K, a ≠ 0 ∧
      W.X j = W.X i * a.val ∧ W.S j = W.S i + W.X i * b.val ∧
      W.N j = (W.N i + b.val) / a.val := by
  obtain ⟨r,d⟩ := W.same_time hi hj li lj
  refine ⟨⟨_,r⟩,⟨_,d⟩,fun e => W.R_ne i j (congrArg Subtype.val e),(W.R_mul i j).symm,?_,?_⟩
  · change W.S j = W.S i + W.X i * W.D i j
    rw [W.D_mul,add_sub_cancel]
  · change W.N j = (W.N i + W.D i j) / W.R i j
    rw [W.D_eq,add_sub_cancel,mul_div_cancel_left₀ _ (W.R_ne i j)]

variable {c d : ℝ}

/-- A rational word is evaluated at a free rational input u. No
parity condition is imposed on that input. -/
def RationalHit (c d : ℝ) : Prop :=
  ∃ a b : ℕ → ℚ, W.scale.Rate (heightSeq a) 0 ∧ W.scale.Rate (heightSeq b) 0 ∧
    ∀ᶠ n in (U : Filter ℕ),
      let y := step^[W.I c n] (x n)
      let r := W.I d n - W.I c n
      Finite.px y r * b n = a n + Finite.ps y r

theorem shadow_affine :
    W.Shadow c d ↔ ∃ a b : W.scale.K, W.R (W.I c) (W.I d) * b.val =
      a.val + W.D (W.I c) (W.I d) := by
  rw [W.shadow_iff]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨-a,b,?_⟩
    rw [h]
    change _ = -a.val + (a.val + _)
    ring
  · rintro ⟨a,b,h⟩
    refine ⟨-a,b,?_⟩
    rw [h]
    change _ = -a.val + (a.val + _)
    ring

theorem shadow_word (h : c ≤ d) : W.Shadow c d ↔ W.RationalHit c d := by
  rw [W.shadow_affine]
  have eq (a b : ℕ → ℚ) :
      (∀ᶠ n in (U : Filter ℕ),
        let y := step^[W.I c n] (x n)
        let r := W.I d n - W.I c n
        Finite.px y r * b n = a n + Finite.ps y r) ↔
      (W.R (W.I c) (W.I d)).val * seq U b = seq U a + (W.D (W.I c) (W.I d)).val := by
    rw [← W.R_word (W.cuts_adjacent h),← W.D_word (W.cuts_adjacent h)]
    exact (seq_eq (f := fun n => Finite.px (step^[W.I c n] (x n)) (W.I d n-W.I c n) * b n)
      (g := fun n => a n + Finite.ps (step^[W.I c n] (x n)) (W.I d n-W.I c n))).symm
  constructor
  · rintro ⟨a,b,e⟩
    refine ⟨W.scale.realiz a.val,W.scale.realiz b.val,
      (W.scale.mem_small _).mp ?_,(W.scale.mem_small _).mp ?_,(eq _ _).mpr ?_⟩
    · rw [W.scale.seq_realiz]
      exact a.property
    · rw [W.scale.seq_realiz]
      exact b.property
    · rw [W.scale.seq_realiz,W.scale.seq_realiz]
      exact congrArg Subtype.val e
  · rintro ⟨a,b,ha,hb,e⟩
    have u := (W.scale.mem_small _).mpr ha
    have v := (W.scale.mem_small _).mpr hb
    exact ⟨⟨⟨_,W.scale.small_le u⟩,u⟩,⟨⟨_,W.scale.small_le v⟩,v⟩,Subtype.ext ((eq _ _).mp e)⟩

theorem common_component {A : Set ℝ} (conn : IsConnected A)
    (sub : A ⊆ W.removed W.Shadow) : ∃ z, ∀ h ∈ A, W.Chart h z := by
  obtain ⟨z,hz⟩ := W.glue W.shadow_chart W.chart_unique conn sub
  exact ⟨z,fun h e => (hz h e).self_of_nhds⟩

/-- Endpoint hypotheses in bit units on the original integer window. -/
theorem time_scaled (V : Window U (Finite.size J) J x)
    {P : Event} {ε : ℝ} (budget : Budget V.p V.T V.BClass V.p)
    (classes : TimeClasses V.T V.BClass) (event : EventData V.T V.BClass P)
    (eps : 0 < ε) (e : ∀ᶠ n in (U : Filter ℕ), Finite.endpointHyp ε (x n) (J n)) :
    V.TimeCrossings V.BClass P ε := by
  apply V.time_crossings budget classes event (Finite.full_time V) _ _ eps
  · apply le_of_tendsto (Finite.bit_start_lim V)
    filter_upwards [e,V.grow_pos] with n hn ng
    rw [div_le_iff₀ ng,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hn.1 log_two_pos.le
  · apply ge_of_tendsto (Finite.bit_end_lim V)
    filter_upwards [e,V.grow_pos] with n hn ng
    rw [le_div_iff₀ ng,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hn.2 log_two_pos.le

end Crossings.Geometry.Window
