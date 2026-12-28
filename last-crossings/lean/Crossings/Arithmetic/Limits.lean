module
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Sequences, ultralimits and scales in Sections 2 to 5. -/
@[expose] public section
noncomputable section
namespace Crossings.Arithmetic
open Filter Set
open scoped Topology

abbrev Ultra (U : Ultrafilter ℕ) (X : Type*) := Germ (U : Filter ℕ) X
abbrev Q (U : Ultrafilter ℕ) := Ultra U ℚ
abbrev seq (U : Ultrafilter ℕ) {X : Type*} (x : ℕ → X) : Ultra U X := Germ.ofFun x

variable {U : Ultrafilter ℕ} {X : Type*} {f g : ℕ → X}

theorem seq_eq : seq U f = seq U g ↔ ∀ᶠ n in (U : Filter ℕ), f n = g n :=
  Germ.coe_eq

theorem seq_ne : seq U f ≠ seq U g ↔ ∀ᶠ n in (U : Filter ℕ), f n ≠ g n := by
  rw [Ne, seq_eq, not_eventually]
  exact Ultrafilter.frequently_iff_eventually

theorem seq_zero [Zero X] : seq U f = 0 ↔ ∀ᶠ n in (U : Filter ℕ), f n = 0 :=
  seq_eq (g := fun _ => 0)

theorem seq_nz [Zero X] : seq U f ≠ 0 ↔ ∀ᶠ n in (U : Filter ℕ), f n ≠ 0 :=
  seq_ne (g := fun _ => 0)

def rep (x : Ultra U X) : ℕ → X := x.out

@[simp] theorem seq_rep (x : Ultra U X) : seq U (rep x) = x :=
  Quotient.out_eq x

theorem rep_seq (U : Ultrafilter ℕ) (f : ℕ → X) : rep (seq U f) =ᶠ[↑U] f :=
  seq_eq.mp (seq_rep (seq U f))

theorem rep_eq {x : Ultra U X} (e : seq U f = x) : f =ᶠ[↑U] rep x :=
  seq_eq.mp (e.trans (seq_rep x).symm)

theorem bounded_limit {a b : ℝ} {x : ℕ → ℝ}
    (h : ∀ᶠ n in (U : Filter ℕ), x n ∈ Icc a b) :
    ∃ c ∈ Icc a b, Tendsto x (U : Filter ℕ) (𝓝 c) := by
  exact isCompact_Icc.ultrafilter_le_nhds (U.map x) (le_principal_iff.mpr h)

theorem has_limit {a b : ℝ} {x : ℕ → ℝ}
    (h : ∀ᶠ n in (U : Filter ℕ), x n ∈ Icc a b) :
    Tendsto x (U : Filter ℕ) (𝓝 (limUnder (U : Filter ℕ) x)) := by
  obtain ⟨c,_,hc⟩ := bounded_limit h
  rwa [hc.limUnder_eq]

structure Scale (U : Ultrafilter ℕ) where
  H : ℕ → ℝ
  large : Tendsto H (U : Filter ℕ) atTop

namespace Scale
variable (s : Scale U)

theorem pos : ∀ᶠ n in (U : Filter ℕ), 0 < s.H n :=
  s.large.eventually (eventually_gt_atTop 0)

theorem one : ∀ᶠ n in (U : Filter ℕ), 1 ≤ s.H n :=
  s.large.eventually (eventually_ge_atTop 1)

include s in
theorem cofinal : (U : Filter ℕ) ≤ atTop := by
  change Tendsto id (U : Filter ℕ) atTop
  apply tendsto_atTop.2
  intro N
  classical
  let F := (Finset.range N).image s.H
  obtain ⟨a, ha⟩ := F.finite_toSet.bddAbove
  filter_upwards [s.large.eventually (eventually_gt_atTop a)] with n hn
  exact le_of_not_gt fun h => (not_lt_of_ge (ha (Finset.mem_image_of_mem _
    (Finset.mem_range.mpr h)))) hn

def Bdd (x : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in (U : Filter ℕ), x n ≤ C * s.H n

def Rate (x : ℕ → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun n => x n / s.H n) (U : Filter ℕ) (𝓝 r)

def rate (x : ℕ → ℝ) : ℝ := limUnder (U : Filter ℕ) (fun n => x n / s.H n)

variable {s} {x y : ℕ → ℝ} {a b : ℝ}

theorem Rate.eq (h : s.Rate x a) : s.rate x = a :=
  Tendsto.limUnder_eq h

theorem Rate.congr (h : s.Rate x a) (e : x =ᶠ[↑U] y) : s.Rate y a :=
  Tendsto.congr' (e.mono fun n he => congrArg (· / s.H n) he) h

theorem Rate.add (h : s.Rate x a) (g : s.Rate y b) :
    s.Rate (fun n => x n + y n) (a+b) := by
  unfold Rate at *
  simp only [add_div]
  exact h.add g

theorem Rate.sub (h : s.Rate x a) (g : s.Rate y b) :
    s.Rate (fun n => x n - y n) (a-b) := by
  unfold Rate at *
  simp only [sub_div]
  exact h.sub g

theorem Rate.neg (h : s.Rate x a) : s.Rate (fun n => -x n) (-a) := by
  unfold Rate at *
  simp only [neg_div]
  exact h.neg

theorem Rate.mul (h : s.Rate x a) (c : ℝ) :
    s.Rate (fun n => c*x n) (c*a) := by
  unfold Rate at *
  simp only [mul_div_assoc]
  exact h.const_mul c

theorem Rate.max (h : s.Rate x a) (g : s.Rate y b) :
    s.Rate (fun n => max (x n) (y n)) (max a b) := by
  unfold Rate at *
  apply (h.max g).congr'
  filter_upwards [s.pos] with n hn
  rcases le_total (x n) (y n) with l|l
  · rw [max_eq_right (div_le_div_of_nonneg_right l hn.le), max_eq_right l]
  · rw [max_eq_left (div_le_div_of_nonneg_right l hn.le), max_eq_left l]

theorem Rate.le (h : s.Rate x a) (g : s.Rate y b)
    (e : ∀ᶠ n in (U : Filter ℕ), x n ≤ y n) : a ≤ b :=
  le_of_tendsto_of_tendsto h g ((e.and s.pos).mono
    fun _ h => div_le_div_of_nonneg_right h.1 h.2.le)

theorem Rate.upper (h : s.Rate x a) (ab : a < b) :
    ∀ᶠ n in (U : Filter ℕ), x n < b * s.H n := by
  filter_upwards [s.pos,Tendsto.eventually h (gt_mem_nhds ab)] with n hp hn
  exact (div_lt_iff₀ hp).mp hn

theorem Rate.lower (h : s.Rate x a) (ba : b < a) :
    ∀ᶠ n in (U : Filter ℕ), b * s.H n < x n := by
  filter_upwards [s.pos,Tendsto.eventually h (lt_mem_nhds ba)] with n hp hn
  exact (lt_div_iff₀ hp).mp hn

theorem Rate.bdd (h : s.Rate x a) : s.Bdd x :=
  ⟨a+1, (h.upper (lt_add_one a)).mono fun _ hn => hn.le⟩

theorem Rate.squeeze (h : s.Rate x a) (g : s.Rate y a) {z : ℕ → ℝ}
    (le : ∀ᶠ n in (U : Filter ℕ), x n ≤ z n ∧ z n ≤ y n) : s.Rate z a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' h g
    ((le.and s.pos).mono fun _ e => div_le_div_of_nonneg_right e.1.1 e.2.le)
    ((le.and s.pos).mono fun _ e => div_le_div_of_nonneg_right e.1.2 e.2.le)

theorem rate_const (s : Scale U) (c : ℝ) : s.Rate (fun _ => c) 0 :=
  s.large.const_div_atTop c

theorem rate_self (s : Scale U) : s.Rate s.H 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [s.pos] with i hi
  exact (div_self hi.ne').symm

theorem Bdd.mono (h : s.Bdd x) (e : ∀ᶠ n in (U : Filter ℕ), y n ≤ x n) : s.Bdd y := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c, (e.and hc).mono fun _ he => he.1.trans he.2⟩

theorem Bdd.add (h : s.Bdd x) (g : s.Bdd y) : s.Bdd (fun n => x n + y n) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  refine ⟨c+d, ?_⟩
  filter_upwards [hc,hd] with n hn gn
  rw [add_mul]
  exact add_le_add hn gn

theorem Bdd.rate_abs (h : s.Bdd (fun n => |x n|)) : s.Rate x (s.rate x) := by
  obtain ⟨c,hc⟩ := h
  apply has_limit (a := -c) (b := c)
  filter_upwards [hc,s.pos] with n hn hp
  rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr hn

theorem Bdd.rate (h : s.Bdd x) (p : ∀ᶠ n in (U : Filter ℕ), 0 ≤ x n) :
    s.Rate x (s.rate x) :=
  Bdd.rate_abs (h.mono (p.mono fun _ hn => (abs_of_nonneg hn).le))


theorem rate_sum {ι : Type*} (t : Finset ι) {a : ι → ℕ → ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ t, s.Rate (a i) (b i)) :
    s.Rate (fun n => ∑ i ∈ t, a i n) (∑ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using s.rate_const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Rate.tendsto (h : s.Rate x a) :
    Tendsto (fun n => x n / s.H n) (U : Filter ℕ) (𝓝 a) := h

theorem Rate.abs (h : s.Rate x a) : s.Rate (fun n => |x n|) |a| := by
  apply h.tendsto.abs.congr'
  filter_upwards [s.pos] with n p
  simp [abs_div,abs_of_pos p]

theorem Rate.bdd_abs (h : s.Rate x a) : s.Bdd (fun n => |x n|) := h.abs.bdd

theorem Bdd.congr (h : s.Bdd x) (e : x =ᶠ[↑U] y) : s.Bdd y :=
  h.mono (e.mono fun _ h => h.ge)

end Scale
end Crossings.Arithmetic
