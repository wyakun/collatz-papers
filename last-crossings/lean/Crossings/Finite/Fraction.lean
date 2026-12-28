module
public import Crossings.Finite.Ordinary
public import Crossings.Finite.Minimum

/-! The fraction of robust ordered tuples, minimized over all lists
of common parameters. The denominator is the full Cartesian power,
with repeated positions retained. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {k s J N x : ℕ} {D S T : Finset ℕ} {C : Format} {X : ℕ → Point}
    {β ε v w t : ℝ}

def share (k s : ℕ) (C : Format) (X : ℕ → Point) (J : ℕ) (D : Finset ℕ)
    (β : ℝ) : ℝ := best s (fun B => scaledCount k C B X J D β) / (D.card:ℝ)^k

theorem share_nonneg : 0 ≤ share k s C X J D β := by unfold share; positivity

theorem share_le {B : Finset ℂ} (b : B.card ≤ s) :
    share k s C X J D β ≤ scaledCount k C B X J D β / (D.card:ℝ)^k :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (best_le _ b)) (by positivity)

theorem share_one : share k s C X J D β ≤ 1 := by
  have q := share_le (k:=k) (C:=C) (X:=X) (J:=J) (D:=D) (β:=β) (B:=∅) (s:=s) (by simp)
  apply q.trans
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast number_le k D _

theorem share_inf :
    share k s C X J D β =
      sInf {r | ∃ B : Finset ℂ, B.card ≤ s ∧
        scaledCount k C B X J D β / (D.card:ℝ)^k = r} := by
  symm
  apply IsLeast.csInf_eq
  obtain ⟨B,b,h⟩ := best_attained s (fun B => scaledCount k C B X J D β)
  refine ⟨⟨B,b,?_⟩,?_⟩
  · rw [share,h]
  · rintro _ ⟨B,b,rfl⟩
    exact share_le b

def root (k : ℕ) (z : ℝ) : ℝ := z ^ ((k:ℝ)⁻¹)

theorem root_pow (hk : 0 < k) (h : 0 ≤ v) : root k v ^ k = v := 
  Real.rpow_inv_natCast_pow h hk.ne'

theorem root_mono (h : 0 ≤ v) (e : v ≤ w) : root k v ≤ root k w :=
  Real.rpow_le_rpow h e (by positivity)

theorem root_nonneg (k : ℕ) (h : 0 ≤ v) : 0 ≤ root k v :=
  Real.rpow_nonneg h _

theorem root_one (k : ℕ) : root k 1 = 1 := Real.one_rpow _

theorem share_lower (hk : 0 < k) (dp : (0:ℝ) < D.card)
    (h : ∀ B : Finset ℂ, B.card ≤ s →
      (max t 0)^k ≤ scaledCount k C B X J D β) :
    t ≤ D.card * root k (share k s C X J D β) := by
  obtain ⟨B,b,e⟩ := best_attained s (fun B => scaledCount k C B X J D β)
  have q := h B b
  rw [e] at q
  apply le_trans (le_max_left t 0)
  apply le_of_pow_le_pow_left₀ hk.ne' (mul_nonneg dp.le (root_nonneg _ share_nonneg))
  rw [mul_pow,root_pow hk share_nonneg,share,mul_div_cancel₀ _ (pow_pos dp k).ne']
  exact q

def shortcutShare (k s : ℕ) (C : Format) (x N : ℕ) (D : Finset ℕ) (β : ℝ) :=
  share k s C (shortcut x) N D β

def allShare (k s : ℕ) (C : Format) (x N : ℕ) (β : ℝ) :=
  shortcutShare k s C x N (range N) β

def oddShare (k s : ℕ) (C : Format) (x N : ℕ) (β : ℝ) :=
  shortcutShare k s C x N (odds x N) β

def ordinaryShare (k s : ℕ) (C : Format) (x N : ℕ) (β : ℝ) :=
  share k s C (ordinary x) (offset x N) (range (offset x N)) β

structure Selection (k s : ℕ) (C : Format) (x N : ℕ) (β ε : ℝ) (S : Finset ℕ) : Prop where
  tuple : 0 < k
  slack : 0 < ε
  positive : 0 < x
  length : (1:ℝ) ≤ N
  digits : bits x ≤ 2*N
  tolerance : 0 ≤ β
  size : abundance*N ≤ (runs x N).card
  inside : S ⊆ range N
  effective : Effective k s C x N S loading β ε
  deleted : mass (runWeight x) (range N \ S) ≤ extra (runWeight x) N + 3*ε*N

theorem PointLaw.selection (law : PointLaw) {x N : ℕ → ℕ} {β : ℕ → ℝ}
    (h : DistinctWindows x N) (t : Tendsto β atTop (𝓝 0)) (p : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format) (ep : 0 < ε) :
    ∀ᶠ j in atTop, ∃ S, Selection k s C (x j) (N j) (β j) ε S := by
  obtain ⟨b,hb,M,sel⟩ := law.select .runs hk s C ep zero_lt_one loading_pos
  filter_upwards [h.positive,h.long.eventually (eventually_ge_atTop M),
      h.grows.eventually (eventually_ge_atTop 1),h.distinct,h.many,h.upper ep,
      h.upper (by norm_num : (0:ℝ) < 2),p,t.eventually (gt_mem_nhds hb)]
    with j hx hn np hd many small small' bp le
  obtain ⟨S,sub,e,w⟩ := sel hx hn (Nat.zero_le _) bp le.le (fun _ _ => Nat.zero_le _)
      (Subset.refl _) hd (fun _ _ => trivial)
  refine ⟨S,hk,ep,hx,np,small',bp,many,sub,e,?_⟩
  change mass (runWeight (x j)) (range (N j) \ S) ≤
    (1+1)*bits (x j) + extra (runWeight (x j)) (N j) + ε*N j at w
  linarith only [small,w]

namespace Selection
variable (h : Selection k s C x N β ε S)
include h

theorem length_pos : (0:ℝ) < N := lt_of_lt_of_le zero_lt_one h.length

theorem events_pos (sub : runs x N ⊆ D) : (0:ℝ) < D.card :=
  (mul_pos abundance_pos h.length_pos).trans_le (h.size.trans (Nat.cast_le.mpr
    (card_le_card sub)))

theorem bounds (i : ℕ) (hi : i ∈ S) : levelAt x i ≤ 3*N :=
  levelAt_bound (Nat.zero_le _) (mem_range.mp (h.inside hi)).le h.digits

theorem shortcut_estimate (sub : runs x N ⊆ D) (inS : T ⊆ S) (inD : T ⊆ D) :
    T.card - ε*N ≤ D.card * root k (shortcutShare k s C x N D β) :=
  share_lower h.tuple (h.events_pos sub) fun _ b =>
    Effective.shortcut_count h.effective h.positive h.tolerance b inS inD (fun i e => h.bounds i (inS e))

theorem ordinary_estimate :
    (S.card:ℝ) + (S.filter (IsOdd x)).card - ε*N ≤
      ((N:ℝ)+(odds x N).card) * root k (ordinaryShare k s C x N β) := by
  have p : (0:ℝ) < (range (offset x N)).card := by
    rw [card_range,offset,Nat.cast_add]
    exact add_pos_of_pos_of_nonneg h.length_pos (Nat.cast_nonneg _)
  have e := share_lower (D:=range (offset x N)) h.tuple p
    (fun B b => Effective.ordinary_count h.effective h.positive h.tolerance h.length b h.inside h.bounds)
  rw [card_range,offset,Nat.cast_add] at e
  exact e


theorem retained (sub : runs x N ⊆ D) (inside : D ⊆ range N) :
    (D.card:ℝ) ≤ gamma*(D ∩ S).card + 3*ε*N := by
  have a := mass_delete (runWeight x) (show D ∩ S ⊆ D from inter_subset_left)
  rw [runs_full_mass inside sub] at a
  have b : D \ (D ∩ S) ⊆ range N \ S := by
    intro i hi
    obtain ⟨d,ns⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨inside d,fun u => ns (mem_inter.mpr ⟨d,u⟩)⟩
  have c : mass (runWeight x) (D ∩ S) ≤ gamma * (D ∩ S).card := mass_gamma .runs x N _
  linarith only [a,c,(mass_mono (run_bounded x) b).trans h.deleted]

theorem fraction (sub : runs x N ⊆ D) (inside : D ⊆ range N) {δ : ℝ}
    (dp : 0 < δ) (allow : 5*ε ≤ δ*abundance) :
    (max (gamma⁻¹-δ) 0)^k ≤ shortcutShare k s C x N D β := by
  have q := h.shortcut_estimate sub (show D ∩ S ⊆ S from inter_subset_right) inter_subset_left
  let f := shortcutShare k s C x N D β
  have p : 0 ≤ f := share_nonneg
  have e : 0 < (D.card:ℝ) := h.events_pos sub
  have l : abundance*N ≤ D.card := h.size.trans (Nat.cast_le.mpr (card_le_card sub))
  have t : 5*ε*N ≤ δ*D.card := by
    rw [mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right allow h.length_pos.le,
      mul_le_mul_of_nonneg_left l dp.le]
  have hi : gamma* ε*N ≤ 2*ε*N := by
    have u := mul_nonneg h.slack.le h.length_pos.le
    linarith only [mul_le_mul_of_nonneg_right gamma_range.2.le u]
  have low : max (gamma⁻¹-δ) 0 ≤ root k f := by
    refine max_le ?_ (root_nonneg _ p)
    apply (mul_le_mul_iff_right₀ e).mp
    apply (mul_le_mul_iff_right₀ gamma_pos).mp
    rw [mul_sub,mul_sub,← mul_assoc,mul_assoc gamma (D.card:ℝ),mul_comm (D.card:ℝ) gamma⁻¹,
      ← mul_assoc,mul_inv_cancel₀ gamma_pos.ne']
    change (D ∩ S).card - ε*N ≤ D.card * root k f at q
    linarith only [h.retained sub inside,hi,t,mul_le_mul_of_nonneg_left q gamma_pos.le,
      mul_le_mul_of_nonneg_right gamma_range.1.le (mul_pos e dp).le]
  exact (pow_le_pow_left₀ (le_max_right _ _) low k).trans_eq (root_pow h.tuple p)

end Selection


variable {x N : ℕ → ℕ} {β : ℕ → ℝ}

/-- Any sample containing all odd-odd starts has the asserted fraction.
This simultaneously includes all inputs, the odd inputs, and those
odd-odd starts themselves. Both the samples and the lists can vary. -/
theorem PointLaw.shortcycles (law : PointLaw)
    (h : DistinctWindows x N) (t : Tendsto β atTop (𝓝 0)) (p : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format) (D : ℕ → Finset ℕ)
    (sub : ∀ᶠ j in atTop, runs (x j) (N j) ⊆ D j ∧ D j ⊆ range (N j)) :
    (gamma^k)⁻¹ ≤ liminf (fun j => shortcutShare k s C (x j) (N j) (D j) (β j)) atTop := by
  let f := fun j => shortcutShare k s C (x j) (N j) (D j) (β j)
  have bound : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall fun _ => share_one)
  have y := (((tolerance_lim (le_refl atTop)).const_sub gamma⁻¹).max
    (tendsto_const_nhds (x:=(0:ℝ)))).pow k
  rw [sub_zero,max_eq_left (inv_nonneg.mpr gamma_pos.le),inv_pow] at y
  refine le_of_tendsto y (Eventually.of_forall ?_)
  intro m
  have ep := div_pos (mul_pos (tolerance_pos m) abundance_pos) (by norm_num : (0:ℝ)<5)
  apply le_liminf_of_le bound.isCoboundedUnder_ge
  filter_upwards [law.selection h t p hk s C ep,sub] with j sel sj
  obtain ⟨S,good⟩ := sel
  exact good.fraction sj.1 sj.2 (tolerance_pos m) (by linarith)

/-- The three designated samples in one statement. -/
theorem PointLaw.three_samples (law : PointLaw)
    (h : DistinctWindows x N) (t : Tendsto β atTop (𝓝 0)) (p : ∀ᶠ j in atTop, 0 ≤ β j)
    (hk : 0 < k) (s : ℕ) (C : Format) :
    (gamma^k)⁻¹ ≤ liminf (fun j => allShare k s C (x j) (N j) (β j)) atTop ∧
    (gamma^k)⁻¹ ≤ liminf (fun j => oddShare k s C (x j) (N j) (β j)) atTop ∧
    (gamma^k)⁻¹ ≤ liminf (fun j =>
      shortcutShare k s C (x j) (N j) (runs (x j) (N j)) (β j)) atTop := by
  have u (j : ℕ) := (runs_sub (x j) (N j)).trans (odds_sub _ _)
  exact ⟨law.shortcycles h t p hk s C (fun j => range (N j))
      (Eventually.of_forall fun j => ⟨u j,Subset.refl _⟩),
    law.shortcycles h t p hk s C (fun j => odds (x j) (N j))
      (Eventually.of_forall fun _ => ⟨runs_sub _ _,odds_sub _ _⟩),
    law.shortcycles h t p hk s C (fun j => runs (x j) (N j))
      (Eventually.of_forall fun j => ⟨Subset.refl _,u j⟩)⟩

end Finite
end Crossings
