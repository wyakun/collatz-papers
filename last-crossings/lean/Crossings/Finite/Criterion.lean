module
public import Crossings.Finite.Trade
public import Crossings.Finite.Cycles
public import Crossings.Frequency

/-! Applications to primitive cycles and to the open-interval
criterion at a fixed starting value. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {x N i k s : ℕ} {C : Format} {B : Finset ℂ} {β : ℕ → ℝ} {ε : ℝ}

theorem frequency_open (x N : ℕ) :
    Frequency.HasLevel x N ↔
      ∃ m : ℤ, bitMin x N < m ∧ (m:ℝ) < levelAt x N := by
  constructor
  · rintro ⟨m,⟨i,hi,h⟩,t⟩
    exact ⟨m,(bitMin_le x hi).trans_lt h,t⟩
  · rintro ⟨m,h,t⟩
    obtain ⟨i,hi,eq⟩ := (bitMin_spec x N).1
    exact ⟨m,⟨i,hi.2,eq.trans_lt h⟩,t⟩

def openAverage (x N : ℕ) : ℝ :=
  (∑ i ∈ range N, if ∃ m : ℤ, bitMin x (i+1) < m ∧ (m:ℝ) < levelAt x (i+1)
    then 1 else 0) / (N:ℝ)

theorem open_criterion (hx : 0 < x) :
    (∃ i, step^[i] x = 1) ↔ liminf (openAverage x) atTop ≤ 1/7 := by
  have e : openAverage x = Frequency.average x := by
    funext n
    simp only [openAverage,Frequency.average,Frequency.hit,frequency_open]
  rw [e,Frequency.criterion hx]

/-- Signs of the nonzero rational coefficients. Zero is slot padding. -/
def Signed (c : ℚ) : Prop := c = 0 ∨ c = 1 ∨ c = -1

def Described (C : Format) (B : Finset ℂ) (x i : ℕ) : Prop :=
  ∃ T : Test C.d C.M C.P (Fin 1), (∀ j, Signed (T.c j)) ∧
    (∀ j r, T.par j r = 1 ∨ T.par j r ∈ B) ∧
    T.value (fun _ => (step^[i] x:ℂ)) = 0 ∧ ∃ Z, T.value Z ≠ 0

def descriptions (C : Format) (B : Finset ℂ) (x N : ℕ) : Finset ℕ :=
  (odds x N).filter (Described C B x)

theorem Described.bad (e : Described C B x i) :
    Bad C.d C.M C.P B 0 (fun _ : Fin 1 => (step^[i] x:ℂ)) := by
  obtain ⟨T,h,p,v,z⟩ := e
  refine ⟨T,⟨?_,p⟩,v,z⟩
  intro j
  rcases h j with l|l|l <;> simp [l]

theorem describe_count (C : Format) (B : Finset ℂ) (x N : ℕ) :
    scaledCount 1 C B (shortcut x) N (odds x N) 0 +
      (descriptions C B x N).card ≤ (odds x N).card := by
  let V := (tuples 1 (odds x N)).filter
    (Dates C B (shortcut x) N (fun i => 0 * bits (shortcut x i).n))
  let f := fun v : Fin 1 → ℕ => v 0
  have inj : Injective f := by
    intro v w e
    funext a
    rw [Subsingleton.elim a 0]
    exact e
  have sub : V.image f ⊆ odds x N \ descriptions C B x N := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨tv,r⟩ := mem_filter.mp hv
    have pos := mem_tuples.mp tv
    refine mem_sdiff.mpr ⟨pos 0,?_⟩
    intro e
    have desc := (mem_filter.mp e).2
    have reach (a : Fin 1) : Moves N (0 * bits (shortcut x (v a)).n) (v a) (v a) :=
      ⟨(mem_odds.mp (pos _)).1,by simp⟩
    have u := (r.2 v reach).2 0 (by simp)
    apply u.1
    have q : states (shortcut x ∘ v) = fun _ : Fin 1 => (step^[f v] x:ℂ) := by
      funext a
      rw [Subsingleton.elim a 0]
      rfl
    rw [q]
    exact Described.bad desc
  have h := card_le_card sub
  have l : descriptions C B x N ⊆ odds x N := filter_subset _ _
  rw [card_image_of_injective _ inj,card_sdiff_of_subset l] at h
  change V.card + _ ≤ _
  have := card_le_card l
  omega

theorem describe_le (b : B.card ≤ s) :
    (descriptions C B x N).card ≤ (1-oddShare 1 s C x N 0) * (odds x N).card := by
  have e : (scaledCount 1 C B (shortcut x) N (odds x N) 0:ℝ) +
      (descriptions C B x N).card ≤ (odds x N).card := by exact_mod_cast describe_count C B x N
  have d := share_le (k:=1) (C:=C) (X:=shortcut x) (J:=N) (D:=odds x N) (β:=0) b
  rw [pow_one] at d
  rcases (Nat.cast_nonneg (α:=ℝ) (odds x N).card).eq_or_lt with a|a
  · rw [← a,mul_zero]
    rw [← a] at e
    exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) e
  unfold oddShare shortcutShare
  linarith only [e,(le_div_iff₀ a).mp d]

theorem PointLaw.few_described (law : PointLaw) (gap : ProductGap)
    (s : ℕ) (C : Format) (ep : 0 < ε) :
    ∃ M : ℕ, ∀ {x N : ℕ}, MinCycle x N → M ≤ N →
      ∀ B : Finset ℂ, B.card ≤ s →
      ((descriptions C B x N).card:ℝ) < (1-gamma⁻¹+ε) * (odds x N).card := by
  by_contra bad
  push Not at bad
  choose x N cycle long B b large using bad
  have h := gap.cycles (tendsto_atTop_mono long tendsto_id) (Eventually.of_forall cycle)
  have low := (law.three_samples h (tendsto_const_nhds (x:=0))
    (Eventually.of_forall (fun _ => le_rfl)) (by decide : 0 < 1) s C).2.1
  rw [pow_one] at low
  have high : liminf (fun j => oddShare 1 s C (x j) (N j) 0) atTop ≤ gamma⁻¹-ε := by
    refine liminf_le_of_le (isBoundedUnder_of_eventually_ge (a:=0)
      (Eventually.of_forall fun _ => share_nonneg)) ?_
    intro a ha
    obtain ⟨j,lo,ab,p⟩ := (ha.and (h.many.and h.tall)).exists
    have op : (0:ℝ) < (odds (x j) (N j)).card :=
      (mul_pos abundance_pos p).trans_le (ab.trans (Nat.cast_le.mpr (card_le_card (runs_sub _ _))))
    apply le_trans lo
    apply (mul_le_mul_iff_left₀ op).mp
    linarith only [large j,describe_le (x:=x j) (N:=N j) (C:=C) (b j)]
  exact (not_lt_of_ge (low.trans high)) (sub_lt_self _ ep)

def line : Format := ⟨1,2,∅⟩

theorem linear_match (h : (step^[i] x:ℂ) ∈ B) : Described line B x i := by
  let b := (step^[i] x:ℂ)
  let T : Test 1 2 ∅ (Fin 1) := {
    c := fun j => if j = 0 then 1 else -1
    exp := fun _ _ => 0
    par := fun j _ => if j = 0 then 1 else b
    var := fun j _ => if j = 0 then some 0 else none }
  have val (Y : Fin 1 → ℂ) : T.value Y = Y 0 - b := by
    simp [T,Test.value,Fin.sum_univ_two]
    ring
  unfold line Described
  dsimp only
  refine ⟨T,?_,?_,?_,?_⟩
  · intro j
    dsimp [T]
    split <;> simp [Signed]
  · intro j z
    dsimp [T]
    split
    · exact Or.inl rfl
    · exact Or.inr h
  · rw [val,sub_self]
  · exact ⟨fun _ => b+1,by rw [val]; simp⟩

def minima : Set ℕ := {x | ∃ N, MinCycle x N}

theorem finite_linear_cover (h : minima.Finite) :
    ∃ B : Finset ℂ, ∀ {x N}, MinCycle x N → ∀ i < N, Described line B x i := by
  refine ⟨h.toFinset.biUnion (fun x => (range (minimalPeriod step x)).image
    (fun i => (step^[i] x:ℂ))),?_⟩
  intro x N p i hi
  apply linear_match
  exact mem_biUnion.mpr ⟨x,h.mem_toFinset.mpr ⟨_,p⟩,
    mem_image.mpr ⟨i,mem_range.mpr (by rwa [p.period]),rfl⟩⟩


theorem cycle_same_word {x y N : ℕ} (p : MinCycle x N) (q : MinCycle y N)
    (e : word N x = word N y) : x = y := by
  have a := affine_word N x
  have b := affine_word N y
  rw [p.closes,e] at a
  rw [q.closes] at b
  let m := ones (word N y)
  have ne : (2:ℤ)^N - 3^m ≠ 0 := by
    intro h
    have eq : (2:ℕ)^N = 3^m := by exact_mod_cast sub_eq_zero.mp h
    have div : 2 ∣ 3^m := eq ▸ dvd_pow_self _ p.length.ne'
    exact Nat.prime_two.not_dvd_one (by
      have f := Nat.prime_two.dvd_of_dvd_pow div
      omega)
  have t : (2:ℤ)^N * x = 3^m * x + intercept N (word N y) := by exact_mod_cast a
  have u : (2:ℤ)^N * y = 3^m * y + intercept N (word N y) := by exact_mod_cast b
  have l : ((2:ℤ)^N - 3^m)*x = ((2:ℤ)^N - 3^m)*y := by linarith
  exact_mod_cast mul_left_cancel₀ ne l

theorem cycle_finite_period (N : ℕ) : {x | MinCycle x N}.Finite :=
  Set.Finite.of_injOn (f:=word N) (Set.mapsTo_univ _ _)
    (fun _ p _ q e => cycle_same_word p q e) Set.finite_univ

theorem cycle_finite_short (M : ℕ) : {x | ∃ N < M, MinCycle x N}.Finite := by
  induction M with
  | zero => simp
  | succ M ih =>
    apply (ih.union (cycle_finite_period M)).subset
    rintro x ⟨N,l,p⟩
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|u
    · exact Or.inr p
    · exact Or.inl ⟨N,u,p⟩

/-- A single common list describing all odd inputs occurs precisely
in the finite-cycle case. For the forward implication linear equations suffice. -/
theorem PointLaw.cycle_criterion (law : PointLaw) (gap : ProductGap) :
    minima.Finite ↔ ∃ (C : Format) (B : Finset ℂ),
      ∀ {x N}, MinCycle x N → ∀ i ∈ odds x N, Described C B x i := by
  constructor
  · intro f
    obtain ⟨B,b⟩ := finite_linear_cover f
    exact ⟨line,B,fun p i hi => b p i (mem_odds.mp hi).1⟩
  rintro ⟨C,B,h⟩
  obtain ⟨M,g⟩ := law.few_described gap B.card C (inv_pos.mpr gamma_pos)
  apply (cycle_finite_short M).subset
  rintro x ⟨N,p⟩
  refine ⟨N,lt_of_not_ge ?_,p⟩
  intro l
  have t := g p l B le_rfl
  have e : descriptions C B x N = odds x N := filter_true_of_mem (h p)
  rw [e,sub_add_cancel,one_mul] at t
  exact t.false


/-- The limiting proportions along arbitrary primitive cycles read
from their minima. -/
theorem PointLaw.primitive_cycles (law : PointLaw) (gap : ProductGap)
    {x N : ℕ → ℕ} (long : Tendsto N atTop atTop)
    (cycle : ∀ᶠ j in atTop, MinCycle (x j) (N j))
    (t : Tendsto β atTop (𝓝 0)) (bp : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format) :
    (gamma^k)⁻¹ ≤ liminf (fun j => allShare k s C (x j) (N j) (β j)) atTop ∧
    (gamma^k)⁻¹ ≤ liminf (fun j => oddShare k s C (x j) (N j) (β j)) atTop ∧
    (gamma^k)⁻¹ ≤ liminf (fun j =>
      shortcutShare k s C (x j) (N j) (runs (x j) (N j)) (β j)) atTop ∧
    gamma/(2*gamma-1) ≤
      liminf (fun j => root k (maximumShare k s C (x j) (N j) (β j))) atTop ∧
    1 - 2*(gamma-1)/(gamma*(gamma+1)) ≤
      liminf (fun j => root k (ordinaryShare k s C (x j) (N j) (β j))) atTop := by
  have h := gap.cycles long cycle
  obtain ⟨all,odd,r⟩ := law.three_samples h t bp hk s C
  refine ⟨all,odd,r,law.terminal_clocks h t bp hk s C ?_⟩
  apply h.small.congr'
  filter_upwards [cycle] with j p
  rw [levelAt,p.closes]

end Finite
end Crossings
