module
public import Crossings.Finite.Suffix

/-! Uniform estimates on a single block. The run and suffix cases
share the same finite mass identity, with different gap estimates. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry

inductive Clock
  | runs
  | suffix

def Clock.w (b : Clock) (x J : ℕ) : ℕ → ℝ :=
  match b with
  | .runs => runWeight x
  | .suffix => suffixWeight x J

def Clock.ok (b : Clock) (x J : ℕ) (β : ℝ) (i : ℕ) : Prop :=
  match b with
  | .runs => True
  | .suffix => Near x J β i

theorem Clock.bounded (b : Clock) (x J : ℕ) : Bounded (b.w x J) := by
  cases b
  · exact run_bounded _
  · exact suffix_bounded _ _

theorem Clock.upper (b : Clock) (x J i : ℕ) : b.w x J i ≤ gamma := by
  cases b
  · unfold w
    dsimp [runWeight]
    split <;> linarith [gamma_range.1]
  · exact (suffix_range _ _ _).2

theorem Clock.ok_mono (b : Clock) {x J i : ℕ} {β β' : ℝ}
    (e : b.ok x J β i) (le : β ≤ β') : b.ok x J β' i := by
  cases b
  · trivial
  · exact le_trans e (mul_le_mul_of_nonneg_right le (bits_nonneg _))

theorem Clock.w_shift (b : Clock) {x a L i N : ℕ} (l : a+L ≤ N) (u : i < L) :
    b.w x N (a+i) ≤ b.w (step^[a] x) L i := by
  cases b
  · have e (j : ℕ) : IsOdd x (a+j) ↔ IsOdd (step^[a] x) j := by
      rw [IsOdd,IsOdd,Nat.add_comm,iterate_add_apply]
    simp only [w,runWeight,Twice,Nat.add_assoc,e]
    exact le_of_eq (by congr)
  · exact truncate_weight x l u

theorem Clock.ok_shift (b : Clock) {x a L i N : ℕ} {β : ℝ} (l : a+L ≤ N) (u : i < L)
    (e : b.ok x N β (a+i)) : b.ok (step^[a] x) L β i := by
  cases b
  · trivial
  · exact truncate_near x l u.le e

variable {U : Ultrafilter ℕ} {H : ℕ → ℝ} {J x : ℕ → ℕ}
    {D : ℕ → Finset ℕ} {β : ℕ → ℝ} {o : ℕ → Point} {B : ℕ → Finset ℂ}
    {k s : ℕ} {C : Format} {R ξ : ℝ}

theorem Clock.charges (b : Clock) (W : Window U H J x)
    (sub : ∀ᶠ n in (U : Filter ℕ), D n ⊆ range (J n))
    (e : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ D n, b.ok (x n) (J n) (β n) i)
    (tβ : Tendsto β U (𝓝 0)) :
    Charges W (cluster U H D) (stock W (fun n => b.w (x n) (J n))) 0
      (stock W (fun n => b.w (x n) (J n)) W.T) := by
  cases b
  · exact run_charges W (cluster_sub W sub)
  · exact suffix_charges W sub e tβ

def heights (x : ℕ → ℕ) : ℕ → ℝ := fun n => bits (x n)

theorem local_window (cof : (U : Filter ℕ) ≤ atTop)
    (grow : Tendsto (heights x) U atTop) (pos : ∀ᶠ n in (U : Filter ℕ), 0 < x n)
    (length : ∀ᶠ n in (U : Filter ℕ), (J n:ℝ) ≤ R*bits (x n)) :
    ∃ W : Window U (heights x) J x, W.p₀ = Real.log 2 := by
  have g := grow.eventually (eventually_gt_atTop 0)
  have t := ultra_bound (U:=U) (A:=0) (B:=R) (f:=fun n => (J n:ℝ)/heights x n) (by
    filter_upwards [g,length] with n hn hl
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,(div_le_iff₀ hn).mpr hl⟩)
  have init : Tendsto (fun n => ht (x n) 0 / heights x n) U (𝓝 (Real.log 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [g] with n hn
    change 0 < bits (x n) at hn
    rw [ht_eq_bits,iterate_zero,id_eq,heights,mul_div_cancel_left₀ _ hn.ne']
  exact ⟨⟨cof,grow,pos,_,t,_,init⟩,rfl⟩

theorem local_min (W : Window U (heights x) J x) (rp : 0 < R)
    (low : ∀ᶠ n in (U : Filter ℕ), bits (x n) ≤ R*bitMin (x n) (J n)) :
    0 < W.h₀ := by
  apply lt_of_lt_of_le (div_pos log_two_pos rp)
  apply ge_of_tendsto W.h₀_lim
  filter_upwards [W.grow_pos,low] with n g l
  rw [ht_min_eq,div_le_div_iff₀ rp g,mul_comm (Real.log 2),heights]
  linarith [mul_le_mul_of_nonneg_right l log_two_pos.le]

theorem PointLaw.local_density (law : PointLaw) (b : Clock)
    (W : Window U (heights x) J x) (start : W.p₀ = Real.log 2) (pos : 0 < W.h₀)
    (sub : ∀ᶠ n in (U : Filter ℕ), D n ⊆ range (J n))
    (sizeB : ∀ᶠ n in (U : Filter ℕ), (B n).card ≤ s)
    (tβ : Tendsto β U (𝓝 0))
    (e : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ D n, b.ok (x n) (J n) (β n) i)
    (nz : ∀ᶠ n in (U : Filter ℕ), (o n).x ≠ 0)
    (bad : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ D n,
      Mark k C (B n) (β n*bits (x n)) (rebase (o n) (shortcut (x n) i))) :
    density U (heights x) (fun n => b.w (x n) (J n)) D ≤
      1 + stock W (fun n => b.w (x n) (J n)) W.T := by
  have tiny : Tendsto (fun n => β n*bits (x n) / heights x n) U (𝓝 0) := by
    apply tβ.congr'
    filter_upwards [W.grow_pos] with n g
    exact (mul_div_cancel_right₀ _ g.ne').symm
  obtain ⟨Q,budget,cov⟩ := law.cluster_cover W sub sizeB tiny nz bad
  have hw : ∀ᶠ n in (U : Filter ℕ), Bounded (b.w (x n) (J n)) :=
    Eventually.of_forall fun _ => b.bounded _ _
  simpa only [W.p_zero,start,div_self log_two_pos.ne',sub_zero] using
    density_bound W hw sub budget pos cov (b.charges W sub e tβ)

/-- Uniform finite block bound in either application. The parameters may depend
on the block. Its left endpoint may be arbitrarily far along the full orbit. -/
theorem PointLaw.block (law : PointLaw) (b : Clock) (k s : ℕ) (C : Format)
    (rp : 0 < R) (xi : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
    ∀ (x J : ℕ) (o : Point) (B : Finset ℂ) (D : Finset ℕ),
    0 < x → o.x ≠ 0 → B.card ≤ s → (M:ℝ) ≤ bits x →
    (J:ℝ) ≤ R * bits x → bits x ≤ R * bitMin x J →
    D ⊆ range J → (∀ i ∈ D, b.ok x J η i) →
    (∀ i ∈ D, Mark k C B (η*bits x) (rebase o (shortcut x i))) →
    mass (b.w x J) D ≤ bits x + extra (b.w x J) J + ξ*bits x := by
  by_contra bad
  push Not at bad
  choose x J o B D hx ho hb tall len low sub ok mark fail using
    fun n => bad (sequenceTolerance n) (tolerance_pos n) n
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have u : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have grow : Tendsto (heights x) U atTop :=
    (tendsto_atTop_mono tall tendsto_natCast_atTop_atTop).mono_left u
  obtain ⟨W,start⟩ := local_window u grow (Eventually.of_forall hx)
    (Eventually.of_forall len)
  have pos := local_min W rp (Eventually.of_forall low)
  have sub' : ∀ᶠ n in (U : Filter ℕ), D n ⊆ range (J n) := Eventually.of_forall sub
  have d := law.local_density b W start pos sub' (Eventually.of_forall hb) (tolerance_lim u)
    (Eventually.of_forall ok) (Eventually.of_forall ho) (Eventually.of_forall mark)
  have hw : ∀ᶠ n in (U : Filter ℕ), Bounded (b.w (x n) (J n)) :=
    Eventually.of_forall fun _ => b.bounded _ _
  have t := stock_lim W hw ⟨W.T_nonneg,le_rfl⟩ W.duration
  have e := le_of_tendsto_of_tendsto ((t.const_add 1).add_const ξ) (density_lim W hw sub')
    (by
      filter_upwards [W.grow_pos] with n g
      rw [le_div_iff₀ g,add_mul,add_mul,one_mul,div_mul_cancel₀ _ g.ne']
      exact (fail n).le)
  linarith


end Finite
end Crossings
