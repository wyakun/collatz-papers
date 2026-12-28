module
public import Crossings.Finite.Linear
public import Mathlib.Topology.Order.MonotoneConvergence

/-! Finite minimizers, the normalized ultralimit at fixed tolerance
and the first monotone limit for the three versions of §6.1. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry MeasureTheory
variable {k s : ℕ} {U : Ultrafilter ℕ} {C : Format}

/-- A genuine finite minimum, attained even though the lists come
from an infinite field. Repetitions in a list have no effect. -/
def best (s : ℕ) (f : Finset ℂ → ℕ) : ℕ :=
  sInf {j | ∃ B : Finset ℂ, B.card ≤ s ∧ f B = j}

theorem best_attained (s : ℕ) (f : Finset ℂ → ℕ) :
    ∃ B : Finset ℂ, B.card ≤ s ∧ f B = best s f :=
  Nat.sInf_mem (s:={j | ∃ B : Finset ℂ, B.card ≤ s ∧ f B = j}) ⟨_,∅,by simp,rfl⟩

theorem best_le {s : ℕ} (f : Finset ℂ → ℕ) {B : Finset ℂ} (h : B.card ≤ s) :
    best s f ≤ f B :=
  csInf_le (OrderBot.bddBelow _) ⟨B,h,rfl⟩

theorem best_mono {s t : ℕ} {f g : Finset ℂ → ℕ} (hs : s ≤ t)
    (le : ∀ B, f B ≤ g B) : best t f ≤ best s g := by
  obtain ⟨B,hB,e⟩ := best_attained s g
  exact (best_le f (hB.trans hs)).trans ((le B).trans e.le)

def StateLevels (C : Format) (B : Finset ℂ) (x N : ℕ) (a b β : ℝ)
    (v : Fin k → ℕ) : Prop :=
  (∀ i, a < v i - β*N ∧ v i + β*N < b) ∧ Injective v ∧
  ∀ j : Fin k → ℕ, (∀ i, Reaches x N (β*N) (v i) (j i)) →
    Injective j ∧ ¬ Bad C.d C.M C.P B (β*N) (states (shortcut x ∘ j))

theorem Levels.state {x N : ℕ} {B : Finset ℂ} {a b β : ℝ} {v : Fin k → ℕ}
    (l : Levels C B x N a b β v) : StateLevels C B x N a b β v :=
  ⟨l.1,l.2.1,fun j h => ⟨(l.2.2 j h).1,((l.2.2 j h).2 _ (fun _ => le_rfl)).1⟩⟩

theorem StateLevels.mono {x N : ℕ} {B : Finset ℂ} {a b β β' : ℝ} {v : Fin k → ℕ}
    (p : StateLevels C B x N a b β v) (le : β' ≤ β) :
    StateLevels C B x N a b β' v := by
  have l := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) N)
  refine ⟨fun i => ⟨(p.1 i).1.trans_le (sub_le_sub_left l _),
    (add_le_add_right l _).trans_lt (p.1 i).2⟩,p.2.1,?_⟩
  intro j hj
  obtain ⟨i,n⟩ := p.2.2 j (fun r => (hj r).mono l)
  exact ⟨i,fun b => n (b.mono (Finset.Subset.refl _) l)⟩

theorem StateLevels.exact {x N : ℕ} {B : Finset ℂ} {a b β : ℝ} {v : Fin k → ℕ}
    (p : StateLevels C B x N a b β v) (band : Band x N a b) (hb : 0 ≤ β) :
    Exact C B x N β v := by
  let j := fun i => hits x N (v i)
  have h0 : 0 ≤ β*N := by positivity
  refine ⟨p.2.1,p.2.2 j (fun i => ?_)⟩
  exact ⟨j i,hits_mono _ _ (sub_le_self _ h0),hits_mono _ _ (le_add_of_nonneg_right h0),
    hits_lt (band.1.trans ((p.1 i).1.le.trans (sub_le_self _ h0)))
      ((le_add_of_nonneg_right h0).trans_lt ((p.1 i).2.trans_le band.2.2)),
    by simpa only [sub_self,abs_zero] using h0⟩

inductive Mode
  | both
  | states
  | exact

def Mode.count (m : Mode) (k : ℕ) (C : Format) (x N : ℕ) (a b β : ℝ) (B : Finset ℂ) : ℕ :=
  match m with
  | .both => levelCount k C B x N a b β
  | .states => number k (levels a b) (StateLevels C B x N a b β)
  | .exact => exactCount k C B x N a b β

variable {x N : ℕ} {a b β β' : ℝ} {B : Finset ℂ}

theorem Mode.antitone (m : Mode) (k : ℕ) (C : Format) (x N : ℕ) (a b : ℝ)
    (B : Finset ℂ) (le : β' ≤ β) : m.count k C x N a b β B ≤ m.count k C x N a b β' B := by
  cases m
  · exact number_mono (fun _ _ h => Levels.mono h (Finset.Subset.refl _) le)
  · exact number_mono (fun _ _ h => StateLevels.mono h le)
  · exact number_mono (fun _ _ h => Exact.mono h (Finset.Subset.refl _) le)

theorem Mode.sandwich (m : Mode) (k : ℕ) (C : Format) (B : Finset ℂ)
    (band : Band x N a b) (hb : 0 ≤ β) :
    levelCount k C B x N a b β ≤ m.count k C x N a b β B ∧
    m.count k C x N a b β B ≤ exactCount k C B x N a b β := by
  cases m
  · exact ⟨le_rfl,levelCount_le_exactCount _ _ _ band hb⟩
  · exact ⟨number_mono (fun _ _ h => Levels.state h),
      number_mono (fun _ _ h => StateLevels.exact h band hb)⟩
  · exact ⟨levelCount_le_exactCount _ _ _ band hb,le_rfl⟩

theorem Mode.bound (m : Mode) (k : ℕ) (C : Format) (B : Finset ℂ)
    (band : Band x N a b) (n : 0 < N) :
    (m.count k C x N a b β B : ℝ) / (N:ℝ)^k ≤ 2^k := by
  have e : m.count k C x N a b β B ≤ (levels a b).card ^ k := by
    cases m <;> exact number_le _ _ _
  have l : (N:ℝ) ≥ 1 := by exact_mod_cast n
  have u := (levels_card band.left_nonneg band.2.1).2
  have w := band.width
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)^k),← mul_pow]
  apply (Nat.cast_le.mpr e).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith [gamma_range.2]) _

def Mode.rate (m : Mode) (k : ℕ) (C : Format) (x N : ℕ) (a b : ℝ) (s : ℕ) (β : ℝ) : ℝ :=
  (best s (m.count k C x N a b β) : ℝ) / (N:ℝ)^k

theorem Mode.rate_bound (m : Mode) (k s : ℕ) (C : Format) (β : ℝ)
    (band : Band x N a b) (n : 0 < N) :
    m.rate k C x N a b s β ∈ Set.Icc 0 (2^k) := by
  obtain ⟨B,_,e⟩ := best_attained s (m.count k C x N a b β)
  rw [rate,← e]
  exact ⟨by positivity,m.bound k C B band n⟩

theorem Mode.rate_mono (m : Mode) (k : ℕ) (C : Format) (x N : ℕ) (a b : ℝ)
    {s t : ℕ} (ls : s ≤ t) (lb : β' ≤ β) :
    m.rate k C x N a b t β ≤ m.rate k C x N a b s β' :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (best_mono ls
    (fun B => m.antitone k C x N a b B lb))) (by positivity)

variable {x N : ℕ → ℕ} {a b : ℕ → ℝ}

def Mode.F (m : Mode) (U : Ultrafilter ℕ) (k : ℕ) (C : Format) (x N : ℕ → ℕ)
    (a b : ℕ → ℝ) (s : ℕ) (β : ℝ) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => m.rate k C (x n) (N n) (a n) (b n) s β)

def Mode.inner (m : Mode) (U : Ultrafilter ℕ) (k : ℕ) (C : Format) (x N : ℕ → ℕ)
    (a b : ℕ → ℝ) (s : ℕ) : ℝ :=
  sSup ((m.F U k C x N a b s) '' Set.Ioi 0)

variable (m : Mode) (W : Window U (size N) N x)
    (band : ∀ᶠ n in (U : Filter ℕ), Band (x n) (N n) (a n) (b n))

include W band

theorem Mode.F_lim (k s : ℕ) (C : Format) (β : ℝ) :
    Tendsto (fun n => m.rate k C (x n) (N n) (a n) (b n) s β)
      (U : Filter ℕ) (𝓝 (m.F U k C x N a b s β)) := by
  apply ultra_bound (A:=0) (B:=2^k)
  filter_upwards [W.grow_pos,band] with n g h
  exact m.rate_bound k s C β h (by exact_mod_cast (show (0:ℝ) < N n from g))

theorem Mode.F_mono (k : ℕ) (C : Format) {s t : ℕ} (ls : s ≤ t) (lb : β' ≤ β) :
    m.F U k C x N a b t β ≤ m.F U k C x N a b s β' :=
  le_of_tendsto_of_tendsto (m.F_lim W band _ _ _ _) (m.F_lim W band _ _ _ _)
    (Eventually.of_forall fun _ => m.rate_mono _ _ _ _ _ _ ls lb)

theorem Mode.F_bdd (k s : ℕ) (C : Format) :
    BddAbove (m.F U k C x N a b s '' Set.Ioi 0) := by
  use m.F U k C x N a b s 0
  rintro _ ⟨_,h,rfl⟩
  exact m.F_mono W band _ _ le_rfl (le_of_lt h)

theorem Mode.F_le_inner (k s : ℕ) (C : Format) {β : ℝ} (hb : 0 < β) :
    m.F U k C x N a b s β ≤ m.inner U k C x N a b s :=
  le_csSup (m.F_bdd W band _ _ _) (Set.mem_image_of_mem _ hb)

theorem Mode.inner_lim (k s : ℕ) (C : Format) :
    Tendsto (m.F U k C x N a b s) (𝓝[>] 0) (𝓝 (m.inner U k C x N a b s)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨_,⟨β,hb,rfl⟩,lt⟩ := exists_lt_of_lt_csSup
      (Set.nonempty_Ioi.image (m.F U k C x N a b s)) hr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with β' h
    exact lt.trans_le (m.F_mono W band _ _ le_rfl (le_of_lt h))
  · intro r hr
    filter_upwards [self_mem_nhdsWithin] with β hb
    exact (m.F_le_inner W band _ _ _ hb).trans_lt hr

theorem Mode.inner_anti (k : ℕ) (C : Format) : Antitone (m.inner U k C x N a b) := by
  intro s t le
  exact le_of_tendsto_of_tendsto (m.inner_lim W band _ _ _) (m.inner_lim W band _ _ _)
    (Eventually.of_forall fun _ => m.F_mono W band _ _ le le_rfl)

theorem Mode.inner_nonneg (k s : ℕ) (C : Format) :
    0 ≤ m.inner U k C x N a b s := by
  apply le_trans _ (m.F_le_inner W band k s C zero_lt_one)
  apply ge_of_tendsto (m.F_lim W band _ _ _ _)
  filter_upwards with n
  unfold rate
  positivity


theorem Mode.outer_lim (k : ℕ) (C : Format) :
    Tendsto (m.inner U k C x N a b) atTop (𝓝 (⨅ s, m.inner U k C x N a b s)) :=
  tendsto_atTop_ciInf (m.inner_anti W band _ _) ⟨0,by
    rintro _ ⟨s,rfl⟩
    exact m.inner_nonneg W band _ _ _⟩

omit W band in
theorem diagonal (u : (U : Filter ℕ) ≤ atTop) {p : ℕ → ℕ → Prop}
    (hp : ∀ l, ∀ᶠ n in (U : Filter ℕ), p n l) :
    ∃ L : ℕ → ℕ, Tendsto L U atTop ∧ ∀ᶠ n in (U : Filter ℕ), p n (L n) := by
  refine ⟨fun n => Nat.findGreatest (p n) n,tendsto_atTop.mpr ?_,?_⟩
  · intro l
    filter_upwards [Eventually.filter_mono u (eventually_ge_atTop l), hp l] with n le h
    exact Nat.le_findGreatest le h
  · filter_upwards [hp 0] with n h
    exact Nat.findGreatest_spec (Nat.zero_le n) h

/-- A failure of the lower bound at fixed s can be witnessed along
the original ultrafilter, by one list sequence and a vanishing tolerance. -/
theorem Mode.low_witness {r : ℝ} (lt : m.inner U k C x N a b s < r) :
    ∃ (β : ℕ → ℝ) (B : ℕ → Finset ℂ),
      (∀ n, 0 < β n) ∧ Tendsto β U (𝓝 0) ∧ (∀ n, (B n).card ≤ s) ∧
      ∀ᶠ n in (U : Filter ℕ),
        (levelCount k C (B n) (x n) (N n) (a n) (b n) (β n) : ℝ) / (N n:ℝ)^k < r := by
  have e (l : ℕ) : ∀ᶠ n in (U : Filter ℕ),
      m.rate k C (x n) (N n) (a n) (b n) s (sequenceTolerance l) < r :=
    (m.F_lim W band _ _ _ _).eventually (gt_mem_nhds
      ((m.F_le_inner W band _ _ _ (tolerance_pos l)).trans_lt lt))
  obtain ⟨L,lg,hl⟩ := diagonal W.cofinal e
  choose B hb em using fun n =>
    best_attained s (m.count k C (x n) (N n) (a n) (b n) (sequenceTolerance (L n)))
  refine ⟨sequenceTolerance ∘ L,B,fun _ => tolerance_pos _,
    (tolerance_lim (le_refl atTop)).comp lg,hb,?_⟩
  filter_upwards [hl,band] with n hn hd
  rw [rate,← em] at hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (m.sandwich k C (B n) hd (tolerance_pos _).le).1)
    (by positivity)) hn


end Finite
end Crossings
