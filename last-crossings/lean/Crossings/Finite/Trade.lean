module
public import Crossings.Finite.Fraction

/-! Simultaneous tradeoffs. A single survivor set controls all three
minimized fractions, even when their minimizing lists differ. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {x N k s : ℕ} {C : Format} {S : Finset ℕ} {β ε τ : ℝ}

theorem keep_odds (h : S ⊆ range N) : S ∩ odds x N = S.filter (IsOdd x) := by
  ext i
  exact ⟨fun m => mem_filter.mpr ⟨(mem_inter.mp m).1,(mem_odds.mp (mem_inter.mp m).2).2⟩,
    fun m => mem_inter.mpr ⟨(mem_filter.mp m).1,mem_filter.mpr
      ⟨h (mem_filter.mp m).1,(mem_filter.mp m).2⟩⟩⟩

theorem keep_count (x : ℕ) (h : S ⊆ range N) :
    (S.card:ℝ) + (odds x N).card ≤ N + (S.filter (IsOdd x)).card := by
  have u := card_le_card (union_subset h (odds_sub x N))
  rw [card_range] at u
  have e := card_union_add_card_inter S (odds x N)
  rw [keep_odds h] at e
  exact_mod_cast (e.ge.trans (Nat.add_le_add_right u _))

def maximumShare (k s : ℕ) (C : Format) (x N : ℕ) (β : ℝ) : ℝ :=
  max (allShare k s C x N β) (oddShare k s C x N β)

def maxBound (x N : ℕ) : ℝ := N / ((N:ℝ) + (gamma-1)*(odds x N).card)

def ordinaryBound (x N : ℕ) : ℝ :=
  1 - 2*(gamma-1)*(odds x N).card / (gamma*((N:ℝ)+(odds x N).card))

structure ThreeClocks (k s : ℕ) (C : Format) (x N : ℕ) (β τ : ℝ) : Prop where
  trade : (N:ℝ) ≤ N * root k (allShare k s C x N β) +
    (gamma-1)*(odds x N).card * root k (oddShare k s C x N β) + τ*N
  high : maxBound x N ≤ root k (maximumShare k s C x N β) + τ
  ordinary : ordinaryBound x N ≤ root k (ordinaryShare k s C x N β) + τ

namespace Selection
variable (h : Selection k s C x N β ε S)
include h

theorem aggregate :
    (N:ℝ) ≤ S.card + (gamma-1)*(S.filter (IsOdd x)).card + 3*ε*N := by
  have m := mass_delete (runWeight x) h.inside
  have e := h.deleted
  unfold extra at e
  rw [runs_mass x S] at m
  have u : S.filter (Twice x) ⊆ S.filter (IsOdd x) :=
    fun _ a => mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.1⟩
  have v := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card u))
    (sub_nonneg.mpr gamma_range.1.le)
  linarith only [m,e,v]

theorem trade :
    (N:ℝ) ≤ N * root k (allShare k s C x N β) +
    (gamma-1)*(odds x N).card * root k (oddShare k s C x N β) + 5*ε*N := by
  have u := h.shortcut_estimate ((runs_sub x N).trans (odds_sub _ _)) (Subset.refl _) h.inside
  rw [card_range] at u
  have y := h.shortcut_estimate (runs_sub x N)
    (show S ∩ odds x N ⊆ S from inter_subset_left) inter_subset_right
  rw [keep_odds h.inside] at y
  have a := mul_le_mul_of_nonneg_left y (sub_nonneg.mpr gamma_range.1.le)
  have b := mul_le_mul_of_nonneg_right gamma_range.2.le (mul_pos h.slack h.length_pos).le
  unfold allShare oddShare
  linarith only [u,a,b,h.aggregate]

theorem high : maxBound x N ≤ root k (maximumShare k s C x N β) + 5*ε := by
  have p := mul_nonneg (sub_nonneg.mpr gamma_range.1.le)
    (Nat.cast_nonneg (α:=ℝ) (odds x N).card)
  have u : root k (allShare k s C x N β) ≤ root k (maximumShare k s C x N β) :=
    root_mono share_nonneg (le_max_left _ _)
  have v : root k (oddShare k s C x N β) ≤ root k (maximumShare k s C x N β) :=
    root_mono share_nonneg (le_max_right _ _)
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg h.length_pos p)).mpr
  linarith only [h.trade,mul_le_mul_of_nonneg_left u h.length_pos.le,
    mul_le_mul_of_nonneg_left v p,mul_nonneg h.slack.le p]

theorem ordinary : ordinaryBound x N ≤ root k (ordinaryShare k s C x N β) + 8*ε := by
  have p : 0 ≤ ((odds x N).card:ℝ) := Nat.cast_nonneg _
  have z : 0 < gamma*((N:ℝ)+(odds x N).card) :=
    mul_pos gamma_pos (add_pos_of_pos_of_nonneg h.length_pos p)
  have c := mul_le_mul_of_nonneg_left (keep_count x h.inside) (sub_nonneg.mpr gamma_range.2.le)
  have d := mul_le_mul_of_nonneg_left h.ordinary_estimate gamma_pos.le
  have u := mul_le_mul_of_nonneg_right gamma_range.1.le (mul_pos h.slack h.length_pos).le
  have v := mul_nonneg (mul_pos gamma_pos h.slack).le p
  unfold ordinaryBound
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ z]
  linarith only [c,d,u,v,h.aggregate,mul_pos h.slack h.length_pos]

theorem clocks (l : 8*ε ≤ τ) : ThreeClocks k s C x N β τ := by
  have m : 5*ε ≤ τ := by linarith [h.slack]
  exact ⟨h.trade.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right m h.length_pos.le)),
    h.high.trans (add_le_add le_rfl m),h.ordinary.trans (add_le_add le_rfl l)⟩

end Selection

variable {x N : ℕ → ℕ} {β : ℕ → ℝ}

/-- All three inequalities with one remainder parameter, equivalent to
the displayed o(N) and o(1) estimates in the three-clock corollary. -/
theorem PointLaw.three_clocks (law : PointLaw)
    (h : DistinctWindows x N) (t : Tendsto β atTop (𝓝 0)) (p : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format) (tp : 0 < τ) :
    ∀ᶠ j in atTop, ThreeClocks k s C (x j) (N j) (β j) τ := by
  have e := law.selection h t p hk s C (by positivity : 0 < τ/8)
  filter_upwards [e] with j hj
  obtain ⟨_,sel⟩ := hj
  exact sel.clocks (by linarith)

theorem DistinctWindows.limit_max (h : DistinctWindows x N)
    (terminal : Tendsto (fun j => levelAt (x j) (N j) / N j) atTop (𝓝 0)) :
    Tendsto (fun j => maxBound (x j) (N j)) atTop (𝓝 (gamma/(2*gamma-1))) := by
  have p : 0 < 1 + (gamma-1) * (1/gamma) :=
    add_pos zero_lt_one (mul_pos (sub_pos.mpr gamma_range.1) (one_div_pos.mpr gamma_pos))
  have y := tendsto_const_nhds (x:=(1:ℝ)) |>.div
    (((h.odd_limit terminal).const_mul (gamma-1)).const_add 1) p.ne'
  have val : 1 / (1 + (gamma-1) * (1/gamma)) = gamma/(2*gamma-1) := by
    have b : 0 < 2*gamma-1 := by linarith [gamma_range.1]
    rw [div_eq_div_iff p.ne' b.ne']
    field_simp [gamma_pos.ne']
    ring
  rw [val] at y
  apply y.congr'
  filter_upwards [h.tall] with j hj
  have np : (N j:ℝ) ≠ 0 := hj.ne'
  have pp : 0 < (N j:ℝ) + (gamma-1)*(odds (x j) (N j)).card :=
    add_pos_of_pos_of_nonneg hj (mul_nonneg (sub_nonneg.mpr gamma_range.1.le)
      (Nat.cast_nonneg _))
  dsimp only [maxBound,Pi.div_apply]
  field_simp

theorem DistinctWindows.limit_ordinary (h : DistinctWindows x N)
    (terminal : Tendsto (fun j => levelAt (x j) (N j) / N j) atTop (𝓝 0)) :
    Tendsto (fun j => ordinaryBound (x j) (N j)) atTop
      (𝓝 (1 - 2*(gamma-1)/(gamma*(gamma+1)))) := by
  have q := h.odd_limit terminal
  have p : 0 < gamma * (1 + 1/gamma) :=
    mul_pos gamma_pos (add_pos zero_lt_one (one_div_pos.mpr gamma_pos))
  have y := (((q.const_mul (2*(gamma-1))).div ((q.const_add 1).const_mul gamma)
    p.ne').const_sub 1)
  have val : 2*(gamma-1)*(1/gamma)/(gamma*(1+1/gamma)) = 2*(gamma-1)/(gamma*(gamma+1)) := by
    have g := gamma_pos
    field_simp
  rw [val] at y
  apply y.congr'
  filter_upwards [h.tall] with j hj
  dsimp only [ordinaryBound,Pi.div_apply]
  have g := gamma_pos
  field_simp


theorem approximate_lower {u v : ℕ → ℝ} {l : ℝ}
    (b : ∀ n, v n ≤ 1)
    (hu : Tendsto u atTop (𝓝 l)) (a : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ v n + ε) :
    l ≤ liminf v atTop := by
  have p : IsBoundedUnder (· ≤ ·) atTop v :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall b)
  have t := (tolerance_lim (le_refl atTop)).const_sub l
  rw [sub_zero] at t
  refine le_of_tendsto t (Eventually.of_forall ?_)
  intro m
  have e := tolerance_pos m
  apply le_liminf_of_le p.isCoboundedUnder_ge
  filter_upwards [hu.eventually (lt_mem_nhds (sub_lt_self _ (half_pos e))),
    a _ (half_pos e)] with n h k
  linarith

/-- In the sublinear-output case both lower bounds have explicit
limits. This includes minima of primitive cycles. -/
theorem PointLaw.terminal_clocks (law : PointLaw)
    (h : DistinctWindows x N) (t : Tendsto β atTop (𝓝 0)) (p : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format)
    (terminal : Tendsto (fun j => levelAt (x j) (N j) / N j) atTop (𝓝 0)) :
    gamma/(2*gamma-1) ≤
      liminf (fun j => root k (maximumShare k s C (x j) (N j) (β j))) atTop ∧
    1 - 2*(gamma-1)/(gamma*(gamma+1)) ≤
      liminf (fun j => root k (ordinaryShare k s C (x j) (N j) (β j))) atTop := by
  constructor
  · refine approximate_lower (fun n => ?_) (h.limit_max terminal) (fun _ ep =>
      (law.three_clocks h t p hk s C ep).mono (fun _ g => g.high))
    exact (root_mono (le_max_of_le_left share_nonneg)
      (max_le share_one share_one)).trans_eq (root_one k)
  · refine approximate_lower (fun n => ?_) (h.limit_ordinary terminal) (fun _ ep =>
      (law.three_clocks h t p hk s C ep).mono (fun _ g => g.ordinary))
    exact (root_mono share_nonneg share_one).trans_eq (root_one k)

end Finite
end Crossings
