module
public import Crossings.Finite.Tuples

/-! The moving-scale corollary on all last crossing dates, including
enlargements with distinct states. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {x N i a k s : ℕ} {D S T : Finset ℕ} {β τ ε h : ℝ} {C : Format} {B : Finset ℂ}

def loading : ℝ := 6*cost+Real.log 2+Real.log 3+3
theorem loading_big : 3 ≤ loading := by
  unfold loading
  linarith [cost_pos,log_two_pos,log_three_pos]
theorem loading_pos : 0 < loading := by linarith [loading_big]

theorem allowance_height (bp : 0 ≤ β) (hx : 0 < x)
    (u : h ≤ levelAt x i+2) :
    β*h ≤ allowance loading β x i := by
  have l := (gradual_levelAt hx).one i
  have m : h ≤ 3*levelAt x i := by linarith
  have p : 0 < 1+β*levelAt x i := by
    have := (gradual_levelAt hx).pos i
    positivity
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left m bp,
    mul_le_mul_of_nonneg_right loading_big p.le]

theorem allowance_jump (bp : 0 ≤ β) (hx : 0 < x)
    (u : h ≤ levelAt x i+2) :
    2*(β*h * cost) + Real.log 3 + Real.log 2 ≤ allowance loading β x i := by
  have l := (gradual_levelAt hx).one i
  have m : h ≤ 3*levelAt x i := by linarith
  have p := mul_nonneg bp ((gradual_levelAt hx).pos i).le
  unfold allowance loading
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m bp) cost_pos.le,
    mul_nonneg log_two_pos.le p,mul_nonneg log_three_pos.le p,cost_pos,p]

theorem levelAt_bound (i0 : a ≤ i) (l : i ≤ N) (b : levelAt x a ≤ 2*N) :
    levelAt x i ≤ 3*N := by
  have d : |levelAt x i-levelAt x a| ≤ |(i:ℝ)-a| := bits_dist x i a
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr i0))] at d
  linarith [(le_abs_self _).trans d,Nat.cast_le (α:=ℝ) |>.mpr l,(Nat.cast_nonneg a : (0:ℝ) ≤ a)]

theorem shortcut_projects (hx : 0 < x) (bp : 0 ≤ β)
    (s : T ⊆ S) (bd : ∀ i ∈ T, levelAt x i ≤ 3*N) :
    Projects x N (shortcut x) id T S loading β (β*(5*N)) := by
  refine ⟨fun _ e => s e,?_,?_,?_,?_⟩
  · intro F
    have sub : T.filter (fun i => id i ∈ F) ⊆ F :=
      fun _ e => (mem_filter.mp e).2
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))
  · intro i hi
    apply mul_le_mul_of_nonneg_left _ bp
    change levelAt x i ≤ 5*N
    linarith [bd _ hi,(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  · intro i _
    exact allowance_height bp hx (le_add_of_nonneg_right (by norm_num))
  intro i _ j mv
  refine (shortcut_jump x i j).mono ?_
  have b := allowance_jump (i:=i) bp hx
    (show levelAt x i ≤ levelAt x i + 2 by linarith)
  have p := mul_nonneg (abs_nonneg ((j:ℝ)-i)) cost_pos.le
  change |(j:ℝ)-i| * cost ≤ allowance loading β x i
  have d : |(j:ℝ)-i| ≤ β * levelAt x i := mv.2
  linarith only [b,mul_le_mul_of_nonneg_right d cost_pos.le,p,log_two_pos,log_three_pos]

theorem scaled_mono {X : ℕ → Point} (l : T ⊆ D) :
    scaledCount k C B X N T β ≤ scaledCount k C B X N D β := by
  apply card_le_card
  intro v hv
  obtain ⟨s,e⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_tuples.mpr (fun i => l (mem_tuples.mp s i)),e⟩

theorem Effective.shortcut_count (e : Effective k s C x N S loading β ε)
    (hx : 0 < x) (bp : 0 ≤ β) (b : B.card ≤ s)
    (sub : T ⊆ S) (td : T ⊆ D) (bd : ∀ i ∈ T, levelAt x i ≤ 3*N) :
    (max (T.card - ε*N) 0)^k ≤ scaledCount k C B (shortcut x) N D β :=
  (e (shortcut_projects hx bp sub bd) b).trans (Nat.cast_le.mpr (scaled_mono td))

theorem mass_gamma (b : Clock) (x N : ℕ) (D : Finset ℕ) :
    mass (b.w x N) D ≤ gamma * D.card := by
  rw [mul_comm]
  simpa [mass] using sum_le_sum (s:=D) (fun i _ => b.upper x N i)

theorem mass_delete (w : ℕ → ℝ) (l : S ⊆ D) :
    mass w (D \ S) + mass w S = mass w D := sum_sdiff l

structure Enlarged (x N : ℕ) (β : ℝ) (D : Finset ℕ) : Prop where
  inside : D ⊆ range N
  include_records : records x N ⊆ D
  near : ∀ i ∈ D, Near x N β i
  distinct : Set.InjOn (fun i => step^[i] x) ↑D

theorem records_enlarged (x N : ℕ) (bp : 0 ≤ β) :
    Enlarged x N β (records x N) :=
  ⟨filter_subset _ _,Subset.refl _,fun _ h => (mem_records.mp h).near bp,records_injective _ _⟩

theorem before_records (h : records x N ⊆ D) (first : ∀ i ∈ D, a ≤ i)
    (l : a ≤ N) : trough x N a = bitMin x N := by
  induction a with
  | zero => exact trough_zero x N
  | succ a ih =>
    have n : ¬Record x N a :=
      fun r => Nat.lt_irrefl a (first a (h (mem_records.mpr r)))
    rw [← trough_const l n]
    exact ih (fun i hi => Nat.le_of_succ_le (first i hi)) (by omega)

theorem Enlarged.start (d : Enlarged x N β D) (m : bitMin x N < N) (ne : D.Nonempty)
    (p : 0 ≤ β) (bp : β ≤ 1/2) :
    ∃ a, a ≤ N ∧ (∀ i ∈ D, a ≤ i) ∧ levelAt x a ≤ 2*N ∧
      levelAt x a ≤ bitMin x N + 2*β*N := by
  let a := D.min' ne
  have ha : a ∈ D := D.min'_mem ne
  have l : a ≤ N := (mem_range.mp (d.inside ha)).le
  have first : ∀ i ∈ D, a ≤ i := fun i hi => D.min'_le i hi
  have u := d.near _ ha
  rw [Near,before_records d.include_records first l] at u
  have q : 0 ≤ levelAt x a := bits_nonneg _
  change levelAt x a - bitMin x N ≤ β * levelAt x a at u
  have low : levelAt x a ≤ 2*N := by linarith [mul_le_mul_of_nonneg_right bp q]
  refine ⟨a,l,first,low,?_⟩
  linarith [mul_le_mul_of_nonneg_left low p]


def RecordsBound (k s : ℕ) (C : Format) (τ β : ℝ) (N₀ : ℕ) : Prop :=
  ∀ {x N : ℕ} {D : Finset ℕ} {B : Finset ℂ}, 0 < x → N₀ ≤ N →
    Enlarged x N β D → B.card ≤ s →
    (gamma^k)⁻¹ * (max (D.card - bitMin x N - τ*N) 0)^k ≤
      scaledCount k C B (shortcut x) N D β

theorem records_bound_of_effective (hx : 0 < x) (hb : B.card ≤ s)
    (d : Enlarged x N β D) (bp : 0 ≤ β) (ep : 0 < ε) (be : β ≤ ε) (slack : 7*ε ≤ τ)
    (first : ∀ i ∈ D, a ≤ i) (low : levelAt x a ≤ 2*N)
    (start : levelAt x a ≤ bitMin x N + 2*β*N)
    (sub : S ⊆ D) (e : Effective k s C x N S loading β ε)
    (weight : mass (suffixWeight x N) (D \ S) ≤
      (1+ε)*levelAt x a + extra (suffixWeight x N) N + ε*N) :
    (gamma^k)⁻¹ * (max (D.card - bitMin x N - τ*N) 0)^k ≤
      scaledCount k C B (shortcut x) N D β := by
  have w := mass_delete (suffixWeight x N) sub
  rw [suffix_mass _ _ d.inside d.include_records] at w
  rw [suffix_extra_end] at weight
  have b : mass (suffixWeight x N) S ≤ gamma * S.card := mass_gamma .suffix x N S
  have g : 0 < gamma := lt_trans zero_lt_one gamma_range.1
  have p : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have l : (D.card:ℝ) - bitMin x N - τ*N ≤ gamma*(S.card - ε*N) := by
    linarith only [w,b,weight,start,mul_le_mul_of_nonneg_right be p,
      mul_le_mul_of_nonneg_left low ep.le,mul_le_mul_of_nonneg_right slack p,
      mul_le_mul_of_nonneg_right gamma_range.2.le (mul_nonneg ep.le p)]
  have h : gamma⁻¹ * max (D.card - bitMin x N - τ*N) 0 ≤ max (S.card - ε*N) 0 := by
    rw [inv_mul_le_iff₀ g]
    exact max_le (l.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) g.le))
      (mul_nonneg g.le (le_max_right _ _))
  have he := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr g.le)
    (le_max_right _ _)) h k
  rw [mul_pow,inv_pow] at he
  exact he.trans (e.shortcut_count hx bp hb (Subset.refl S) sub
    (fun i hi => levelAt_bound (first i (sub hi)) (mem_range.mp (d.inside (sub hi))).le low))

/-- Corollary on all real last crossing dates, with its full distinct-state
enlargement. In fact every smaller nonnegative tolerance works as well. -/
theorem PointLaw.records_bound (law : PointLaw) (hk : 0 < k) (s : ℕ) (C : Format)
    (tp : 0 < τ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ N₀ : ℕ, ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      RecordsBound k s C τ β N₀ := by
  let ε := τ/7
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨b,p,N₀,select⟩ := law.select .suffix hk s C ep ep loading_pos
  refine ⟨min b (min ε (1/2)),lt_min p (lt_min ep (by norm_num)),N₀,?_⟩
  intro β bp be x N D B hx hn d hb
  have vac (h : (D.card:ℝ) ≤ bitMin x N) :
      (gamma^k)⁻¹ * (max (D.card - bitMin x N - τ*N) 0)^k ≤
        scaledCount k C B (shortcut x) N D β := by
    rw [max_eq_right (by linarith [mul_nonneg tp.le (Nat.cast_nonneg N)] :
      (D.card:ℝ) - bitMin x N - τ*N ≤ 0),zero_pow hk.ne',mul_zero]
    exact Nat.cast_nonneg _
  rcases le_or_gt (N:ℝ) (bitMin x N) with big|small
  · exact vac ((Nat.cast_le.mpr ((card_le_card d.inside).trans (card_range _).le)).trans big)
  obtain e|ne := D.eq_empty_or_nonempty
  · exact vac (by rw [e,card_empty,Nat.cast_zero]; exact bitMin_nonneg _ _)
  rw [le_min_iff,le_min_iff] at be
  obtain ⟨a,an,first,low,start⟩ := d.start small ne bp be.2.2
  obtain ⟨S,sub,eff,w⟩ := select hx hn an bp be.1 first d.inside d.distinct d.near
  exact records_bound_of_effective hx hb d bp ep be.2.1 (by unfold ε; linarith)
    first low start sub eff w


end Finite
end Crossings
