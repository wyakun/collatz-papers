module
public import Crossings.Finite.Shell

/-! Accumulate the local mass inequalities. In the suffix application
we charge the difference in endpoint heights and retain a discount for
the global minimum. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {x N a i j J : ℕ} {D : Finset ℕ} {A β R L ξ : ℝ}

def cumulative (w : ℕ → ℝ) (D : Finset ℕ) (a : ℕ) : ℝ :=
  ∑ i ∈ range a, if i ∈ D then w i else 0

def segment (D : Finset ℕ) (a J : ℕ) : Finset ℕ :=
  (range J).filter fun i => a+i ∈ D

theorem cumulative_diff (w : ℕ → ℝ) (D : Finset ℕ) (a J : ℕ) :
    cumulative w D (a+J) - cumulative w D a =
      mass (fun i => w (a+i)) (segment D a J) := by
  rw [cumulative,cumulative,sum_range_add,add_sub_cancel_left,mass,segment,sum_filter]

theorem cumulative_end (w : ℕ → ℝ) (h : D ⊆ range N) :
    cumulative w D N = mass w D := by
  have e : (range N).filter (· ∈ D) = D := by
    ext i
    exact ⟨fun u => (mem_filter.mp u).2,fun u => mem_filter.mpr ⟨h u,u⟩⟩
  rw [cumulative,← sum_filter,e,mass]

theorem cumulative_start (w : ℕ → ℝ) (h : ∀ i ∈ D, a ≤ i) :
    cumulative w D a = 0 := by
  apply sum_eq_zero
  intro i hi
  exact ite_eq_right fun e => (mem_range.mp hi).not_ge (h _ e)

theorem run_shift (x a J : ℕ) :
    extra (runWeight (step^[a] x)) J = extra (runWeight x) (a+J) - extra (runWeight x) a := by
  have e (i : ℕ) : runWeight x (a+i) = runWeight (step^[a] x) i := by
    have d (j : ℕ) : IsOdd x (a+j) ↔ IsOdd (step^[a] x) j := by
      rw [IsOdd,IsOdd,Nat.add_comm,iterate_add_apply]
    simp only [runWeight,Twice,Nat.add_assoc,d]
    congr
  unfold extra mass
  rw [sum_range_add,Nat.cast_add]
  simp only [e]
  ring

namespace Clock
variable (b : Clock)

def fee (ξ : ℝ) : ℝ :=
  match b with
  | .runs => 1 + ξ
  | .suffix => 2 + ξ

def discount (x N : ℕ) : ℝ :=
  match b with
  | .runs => 0
  | .suffix => bitMin x N

def account (x i : ℕ) : ℝ :=
  match b with
  | .runs => extra (runWeight x) i
  | .suffix => levelAt x i

theorem settle (l : a+J ≤ N) :
    levelAt x a + extra (b.w (step^[a] x) J) J + ξ * levelAt x a ≤
      b.fee ξ * levelAt x a - b.discount x N + (b.account x (a+J) - b.account x a) := by
  cases b
  · rw [w,run_shift,fee,discount,account,account]
    exact le_of_eq (by ring)
  · have low : bitMin x N ≤ bitMin (step^[a] x) J := by
      rw [← trough_zero,← trough_zero (step^[a] x)]
      exact (trough_mono x (Nat.zero_le a) (show a ≤ N by omega)).trans
        (truncate_trough x l (Nat.zero_le J))
    rw [w,suffix_extra_end,fee,discount,account,account]
    unfold levelAt
    rw [← iterate_add_apply,Nat.add_comm J]
    linarith

theorem finish (x a N : ℕ) (lp : 0 < L) :
    b.fee ξ * levelAt x a - b.discount x N + (b.account x N - b.account x a) +
      b.fee ξ * (N/L) ≤ (1+ξ) * levelAt x a + extra (b.w x N) N + (2+ξ) * (N/L) := by
  cases b
  · rw [w,fee,discount,account,account]
    linarith [show 0 ≤ (N:ℝ)/L from div_nonneg (Nat.cast_nonneg _) lp.le,
      (extra_le (run_bounded x) a).1]
  · rw [w,fee,discount,account,account,suffix_extra_end]
    unfold levelAt
    exact le_of_eq (by ring)

theorem discharge (xi : 0 < ξ) (lp : 0 < L) (hx : 0 < x)
    (an : a ≤ N) (start : ∀ i ∈ D, a ≤ i) (sub : D ⊆ range N)
    (localBound : ∀ i J, a ≤ i → i+J ≤ N →
      elapsed (levelAt x) (i+J) - elapsed (levelAt x) i ≤ 2*L+2 →
      (segment D i J).Nonempty →
      mass (b.w (step^[i] x) J) (segment D i J) ≤ levelAt x i +
        extra (b.w (step^[i] x) J) J + ξ * levelAt x i) :
    mass (b.w x N) D ≤ (1+ξ) * levelAt x a + extra (b.w x N) N + (2+ξ) * (N/L) := by
  let F := fun i => cumulative (b.w x N) D i - b.account x i
  have fp : 0 ≤ b.fee ξ := by cases b <;> simp only [fee] <;> linarith
  have mp : 0 ≤ b.discount x N := by
    cases b
    · exact le_rfl
    · exact bitMin_nonneg _ _
  have block (i j : ℕ) (ai : a ≤ i) (ij : i ≤ j) (jn : j ≤ N)
      (dist : elapsed (levelAt x) j - elapsed (levelAt x) i ≤ 2*L+2) :
      F j - F i ≤ b.fee ξ * levelAt x i - b.discount x N := by
    obtain ⟨J,rfl⟩ := Nat.exists_eq_add_of_le ij
    have small : cumulative (b.w x N) D (i+J) - cumulative (b.w x N) D i ≤
        levelAt x i + extra (b.w (step^[i] x) J) J + ξ * levelAt x i := by
      rw [cumulative_diff]
      rcases eq_empty_or_nonempty (segment D i J) with e|e
      · rw [e,mass,sum_empty]
        have p := (gradual_levelAt hx).pos i
        exact add_nonneg (add_nonneg p.le (extra_le (b.bounded _ _) J).1)
          (mul_nonneg xi.le p.le)
      apply le_trans _ (localBound i J ai jn dist e)
      exact sum_le_sum (fun n hn => b.w_shift jn (mem_range.mp (mem_filter.mp hn).1))
    unfold F
    linarith only [small,b.settle (ξ:=ξ) (x:=x) jn]
  have h := (gradual_levelAt hx).chain an lp fp mp block
  dsimp only [F] at h
  rw [cumulative_end _ sub,cumulative_start _ start] at h
  linarith only [h,b.finish (ξ:=ξ) x a N lp]

end Clock

theorem block_compare (hx : 0 < x) (lp : 0 < L)
    (e : elapsed (levelAt x) (a+J) - elapsed (levelAt x) a ≤ 2*L+2) :
    let R := (2*L+2) * Real.exp (2*(2*L+2))
    (J:ℝ) ≤ R * levelAt x a ∧ levelAt x a ≤ R * bitMin (step^[a] x) J ∧
    ∀ i ≤ J, levelAt x (a+i) ≤ R * levelAt x a := by
  let g := gradual_levelAt hx
  let E := Real.exp (2*(2*L+2))
  have cmp (i : ℕ) (u : i ≤ J) :
      levelAt x (a+i) ≤ E * levelAt x a ∧ levelAt x a ≤ E * levelAt x (a+i) :=
    g.comparable (Nat.le_add_right a _) (by linarith [g.mono (Nat.add_le_add_left u a)])
  have mult (i : ℕ) : E * levelAt x i ≤ (2*L+2)*E * levelAt x i := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_pos (Real.exp_pos _) (g.pos i)).le (by linarith)
  refine ⟨?_,?_,fun i u => (cmp i u).1.trans (mult _)⟩
  · simpa using g.length (Nat.le_add_right a _) e
  · obtain ⟨i,hi,eq⟩ := (bitMin_spec (step^[a] x) J).1
    change bits (step^[i] (step^[a] x)) = bitMin (step^[a] x) J at eq
    rw [← iterate_add_apply,Nat.add_comm] at eq
    rw [← eq]
    exact (cmp i hi.2).2.trans (mult _)

def allowance (A β : ℝ) (x i : ℕ) : ℝ := A * (1 + β * levelAt x i)

/-- Only failures at positions of sufficiently large height enter this estimate.
The number of remaining low positions is estimated separately by injectivity. -/
theorem PointLaw.global (law : PointLaw) (b : Clock) (k s : ℕ) (C : Format)
    (xi : 0 < ξ) (lp : 0 < L) (ap : 0 < A) :
    ∃ β₀ M₀ : ℝ, 0 < β₀ ∧
      ∀ (x N a : ℕ) (B : Finset ℂ) (D : Finset ℕ) (β : ℝ), 0 < x → a ≤ N →
      B.card ≤ s → 0 ≤ β → β ≤ β₀ → (∀ i ∈ D, a ≤ i) → D ⊆ range N →
      (∀ i ∈ D, M₀ ≤ levelAt x i) → (∀ i ∈ D, b.ok x N β i) →
      (∀ i ∈ D, Mark k C B (allowance A β x i) (shortcut x i)) →
      mass (b.w x N) D ≤ (1+ξ)*levelAt x a + extra (b.w x N) N + (2+ξ) * (N/L) := by
  let R := (2*L+2) * Real.exp (2*(2*L+2))
  have rp : 0 < R := by unfold R; positivity
  obtain ⟨η,ep,M,block⟩ := law.block b k s C rp xi
  refine ⟨min η (η/(2*A*R)),R * max (M:ℝ) (2*A/η),lt_min ep (by positivity),?_⟩
  intro x N a B D β hx an hb bp be start sub tall ok mark
  refine b.discharge xi lp hx an start sub ?_
  intro i J _ endJ dist ne
  obtain ⟨len,low,up⟩ := block_compare hx lp dist
  obtain ⟨z,hz⟩ := ne
  obtain ⟨sz,wz⟩ := mem_filter.mp hz
  have big := (mul_le_mul_iff_right₀ rp).mp ((tall _ wz).trans (up z (mem_range.mp sz).le))
  obtain ⟨mh,ah⟩ := max_le_iff.mp big
  refine block _ J (shortcut x i) B (segment D i J) (iter_pos hx i) (px_ne _ _)
    hb mh len low (filter_subset _ _) ?_ ?_
  · intro j hj
    obtain ⟨sj,wj⟩ := mem_filter.mp hj
    exact b.ok_mono (b.ok_shift endJ (mem_range.mp sj) (ok _ wj))
      (be.trans (min_le_left _ _))
  · intro j hj
    obtain ⟨sj,wj⟩ := mem_filter.mp hj
    rw [← rebase_shortcut]
    refine (mark _ wj).mono (Subset.refl _) ?_
    have t : β*(2*A*R) ≤ η := (le_div_iff₀ (by positivity)).mp (be.trans (min_le_right _ _))
    have y := mul_le_mul_of_nonneg_right t ((gradual_levelAt hx).pos i).le
    have u := mul_le_mul_of_nonneg_left (up j (mem_range.mp sj).le) (mul_nonneg ap.le bp)
    change A * (1 + β * levelAt x (i+j)) ≤ η * levelAt x i
    change A * β * levelAt x (i+j) ≤ A * β * (R * levelAt x i) at u
    linarith only [y,u,(div_le_iff₀ ep).mp ah]


theorem short_card {M : ℝ} (inj : Set.InjOn (fun i => step^[i] x) ↑D)
    (small : ∀ i ∈ D, levelAt x i < M) :
    (D.card:ℝ) ≤ (⌈Real.exp (M*Real.log 2)⌉₊:ℕ) := by
  let f := fun i => step^[i] x
  have sub : D.image f ⊆ range ⌈Real.exp (M*Real.log 2)⌉₊ := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rw [mem_range,Nat.lt_ceil]
    have b : (f i:ℝ)+1 < Real.exp (M*Real.log 2) := by
      rw [← Real.log_lt_iff_lt_exp (by positivity)]
      exact (div_lt_iff₀ log_two_pos).mp (small _ hi)
    linarith
  have t := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at t
  exact Nat.cast_le.mpr t

def flagged (k : ℕ) (C : Format) (x : ℕ) (A β : ℝ) (B : Finset ℂ) (i : ℕ) : Prop :=
  Mark k C B (allowance A β x i) (shortcut x i)

def Clean (k s : ℕ) (C : Format) (x : ℕ) (A β : ℝ) (S : Finset ℕ) (t : ℝ) : Prop :=
  ∀ B : Finset ℂ, B.card ≤ s →
    ((S.filter (flagged k C x A β B)).card:ℝ) ≤ t

/-- Concatenate parameter lists until no single further list can mark
more than the specified number of survivors. -/
theorem saturation (k s : ℕ) (C : Format) (x : ℕ) (A β : ℝ) {t : ℝ} (tp : 0 ≤ t)
    {n : ℕ} (bound : (D.card:ℝ) ≤ n*t) :
    ∃ (B : Finset ℂ) (S : Finset ℕ), B.card ≤ n*s ∧ S ⊆ D ∧
      (∀ i ∈ D \ S, flagged k C x A β B i) ∧ Clean k s C x A β S t := by
  induction n generalizing D with
  | zero =>
    refine ⟨∅,D,by simp,Subset.refl _,by simp,?_⟩
    intro B _
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (bound.trans (by simpa using tp))
  | succ n ih =>
    by_cases c : Clean k s C x A β D t
    · exact ⟨∅,D,by simp,Subset.refl _,by simp,c⟩
    unfold Clean at c
    push Not at c
    obtain ⟨B,hb,h⟩ := c
    let E := D.filter fun i => ¬ flagged k C x A β B i
    have size : (E.card:ℝ) ≤ n*t := by
      have z := D.card_filter_add_card_filter_not (flagged k C x A β B)
      change (D.filter _).card + E.card = D.card at z
      have r := congrArg (Nat.cast : ℕ → ℝ) z
      rw [Nat.cast_add] at r
      rw [Nat.cast_add,Nat.cast_one] at bound
      linarith
    obtain ⟨B',S,b',sub,f,clean⟩ := ih size
    refine ⟨B' ∪ B,S,(card_union_le _ _).trans ?_,sub.trans (filter_subset _ _),?_,clean⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add b' hb
    intro i hi
    obtain ⟨d,ns⟩ := mem_sdiff.mp hi
    by_cases g : flagged k C x A β B i
    · exact Mark.mono g subset_union_right le_rfl
    · exact Mark.mono (f _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨d,g⟩,ns⟩))
        subset_union_left le_rfl


/-- Uniform simultaneous deletion. The complexity bound s here applies to
the augmented list. Low dates need only be distinct on D. -/
theorem PointLaw.survivors (law : PointLaw) (b : Clock) (k s : ℕ) (C : Format)
    {η ε : ℝ} (ep : 0 < ε) (xi : 0 < ξ) (ap : 0 < A) (tp : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ N₀ : ℕ, ∀ {x N a : ℕ} {D : Finset ℕ} {β : ℝ},
      0 < x → N₀ ≤ N → a ≤ N → 0 ≤ β → β ≤ β₀ → (∀ i ∈ D, a ≤ i) →
      D ⊆ range N → Set.InjOn (fun i => step^[i] x) ↑D → (∀ i ∈ D, b.ok x N β i) →
      ∃ S : Finset ℕ, S ⊆ D ∧ Clean k s C x A β S (η*N) ∧
        mass (b.w x N) (D \ S) ≤ (1+ξ)*levelAt x a + extra (b.w x N) N + ε*N := by
  let L := 2*(2+ξ)/ε
  have lp : 0 < L := by unfold L; positivity
  let n := ⌈1/η⌉₊
  obtain ⟨β₀,M,p,h⟩ := law.global b k (n*s) C xi lp ap
  let K := ⌈Real.exp (M*Real.log 2)⌉₊
  refine ⟨β₀,p,⌈4*(K:ℝ)/ε⌉₊,?_⟩
  intro x N a D β hx hn an bp le start sub inj ok
  have cn : (D.card:ℝ) ≤ n*(η*N) := by
    have e : (D.card:ℝ) ≤ N := by exact_mod_cast (card_le_card sub).trans (card_range N).le
    rw [← mul_assoc]
    exact e.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ((div_le_iff₀ tp).mp
      (Nat.le_ceil _)))
  obtain ⟨B,S,hb,hs,f,good⟩ :=
    saturation k s C x A β (mul_nonneg tp.le (Nat.cast_nonneg N)) cn
  refine ⟨S,hs,good,?_⟩
  let E := (D \ S).filter fun i => M ≤ levelAt x i
  let F := (D \ S).filter fun i => levelAt x i < M
  have subE : E ⊆ D := (filter_subset _ _).trans sdiff_subset
  have subF : F ⊆ D := (filter_subset _ _).trans sdiff_subset
  have bound := h x N a B E β hx an hb bp le (fun i hi => start i (subE hi)) (subE.trans sub)
    (fun _ hi => (mem_filter.mp hi).2) (fun i hi => ok i (subE hi))
    (fun _ hi => f _ (mem_filter.mp hi).1)
  have cheap : mass (b.w x N) F ≤ ε*N/2 := by
    have u : (F.card:ℝ) ≤ K := short_card (inj.mono (by exact subF))
      (fun i hi => (mem_filter.mp hi).2)
    have v : 4*(K:ℝ) ≤ N*ε := (div_le_iff₀ ep).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
    linarith [mass_le (b.bounded x N) F]
  have eq : (2+ξ) * (N/L) = ε*N/2 := by
    unfold L
    have : 0 < 2+ξ := by linarith
    field_simp
  have both : D \ S ⊆ E ∪ F := by
    intro i hi
    rcases le_or_gt M (levelAt x i) with l|l
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,l⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,l⟩))
  exact (mass_mono (b.bounded x N) both).trans
    ((mass_union (b.bounded x N) E F).trans (by linarith only [eq,bound,cheap]))


end Finite
end Crossings
