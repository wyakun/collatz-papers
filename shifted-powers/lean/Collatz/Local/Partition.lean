module

public import Collatz.Local.Series

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

variable {a x y : R} {n k e K c : ℕ} {f : R[X]}

lemma agree_valuation (hx : x ≠ a) :
    Agree n x a ↔ n ≤ (x-a).valuation := by
  rw [agree_norm,norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hx),Nat.cast_ofNat,
    zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2),neg_le_neg_iff,Int.ofNat_le]

lemma split_ball (h : Agree n y x) :
    Agree (n+1) y x ∨ Agree (n+1) y (x+2^n) := by
  obtain ⟨u,rfl⟩ := h.offset
  rcases agree_one u with hu|hu
  · left
    simpa using (agree_shift x u 0 n 1).mpr hu
  right
  simpa using (agree_shift x u 1 n 1).mpr hu

lemma child_disjoint (h : Agree (n+1) y x) (ha : Agree (n+1) y (x+2^n)) : False := by
  apply branch_out x n 0
  simpa [branch] using ha.symm.trans h

/-- Each noncentral point lies in exactly one of the `2^e` subballs
of the annulus indexed by its valuation. -/
theorem shell_subballs (hx : x ≠ a) (e : ℕ) :
    (x-a).valuation = k ↔
      ∃! i : Fin (2^e), Agree (k+1+e) x (branch a k i) := by
  constructor
  · intro hk
    have h := ((agree_valuation hx).mpr hk.ge)
    have hh := (split_ball h).resolve_left (fun he => by
      have := (agree_valuation hx).mp he
      omega)
    obtain ⟨u,rfl⟩ := hh.offset
    refine ⟨⟨u.appr e,appr_lt _ _⟩,(agree_shift _ _ _ _ _).mpr (agree_appr _ _),?_⟩
    intro i hi
    exact Fin.ext ((agree_nat_lt i.isLt (appr_lt u e)).mp
      (((agree_shift _ u (i:R) (k+1) e).mp hi).symm.trans (agree_appr _ _)))
  rintro ⟨i,hi,-⟩
  have h' : Agree (k+1) x (a+2^k) :=
    (hi.mono (by omega : k+1 ≤ k+1+e)).trans (agree_add _ _ _)
  have ha : Agree k x a := (h'.mono (by omega : k ≤ k+1)).trans
    (by simpa using agree_add a 1 k)
  have h := (agree_valuation hx).mp ha
  exact le_antisymm (Nat.lt_succ_iff.mp (lt_of_not_ge
    (fun e' => child_disjoint ((agree_valuation hx).mpr e') h'))) h

theorem shell_mass (a : R) (k e t : ℕ) :
    rings (fun _ => 1) t e a k = 1 / 2^(k+1) := by
  have h (n : ℕ) : avg (fun _ => 1) t n a = 1 / 2^n :=
    avg_const (fun _ _ => rfl) _
  rw [rings_eq (by intro _ _ _; rfl),h,h,pow_succ]
  ring

theorem Charts.isolation (h : Charts f a K c e) (ha : Agree K x a)
    (hx : x ≠ a) : x ∉ Critical f := by
  obtain ⟨i,hi,-⟩ := (shell_subballs hx e).mp rfl
  exact h.regular _ ((agree_valuation hx).mp ha) _ _ hi

theorem Charts.prefix (h : Charts f a K c e) (hk : K ≤ k) (i : ℕ)
    (hx : Agree (k+1+e) x (branch a k i)) :
    word (f.eval x) (mult f a*k+c) = word (f.eval a) (mult f a*k+c) := by
  apply word_iff.mpr
  apply h.contact _ hk
  apply (hx.mono (by omega : k ≤ k+1+e)).trans
  rw [branch_eq]
  exact agree_add _ _ _

/-- A terminal ball in a finite binary subdivision. A critical ball
is further split by `shell_subballs`. -/
def Tile (f : R[X]) (b : ℕ × R) : Prop :=
  ((∀ y, Agree b.1 y b.2 → y ∉ Critical f) ∧ ∃ m > 0, Zoom f.eval b.2 b.1 m) ∨
  (b.2 ∈ Critical f ∧ ∃ c e, Charts f b.2 b.1 c e)

private def Tiled (f : R[X]) (n : ℕ) (x : R) : Prop :=
  ∃ s : Finset (ℕ × R), (∀ b ∈ s, Tile f b) ∧
    (∀ b ∈ s, ∀ y, Agree b.1 y b.2 → Agree n y x) ∧
    ∀ y, Agree n y x → ∃! b, b ∈ s ∧ Agree b.1 y b.2

private lemma tile_here (hf : 0 < f.natDegree) (x : R) : ∃ n, Tiled f n x := by
  have ha : ∃ n, Tile f (n,x) := by
    by_cases hx : x ∈ Critical f
    · obtain ⟨K,c,e,h⟩ := charts hf x
      exact ⟨K,Or.inr ⟨hx,c,e,h⟩⟩
    obtain ⟨k,hk⟩ := eventually_atTop.1 (isolated hf x)
    let n := k + (f.derivative.eval x).valuation + 1
    refine ⟨n,Or.inl ⟨?_,_,by show 0 < n+_; unfold n; omega,
      zoom_at_regular (a := x) (f := f) hx (by show _ < n; unfold n; omega)⟩⟩
    intro y hy
    by_cases h : y = x
    · exact h.symm ▸ hx
    exact hk n (by unfold n; omega) _ hy h
  obtain ⟨n,hn⟩ := ha
  refine ⟨n,{(n,x)},by simpa,by simp,fun y hy => ?_⟩
  exact ⟨(n,x),⟨mem_singleton_self _,hy⟩,fun _ hb => mem_singleton.mp hb.1⟩

private lemma tile_union (h : Tiled f (n+1) x)
    (h' : Tiled f (n+1) (x+2^n)) : Tiled f n x := by
  obtain ⟨s,hs,ss,us⟩ := h
  obtain ⟨t,ht,st,ut⟩ := h'
  refine ⟨s ∪ t,fun b hb => (mem_union.mp hb).elim (hs b) (ht b),?_,?_⟩
  · intro b hb y hy
    rcases mem_union.mp hb with hb|hb
    · exact (ss b hb y hy).mono (by omega)
    exact ((st b hb y hy).mono (by omega : n ≤ n+1)).trans
      (by simpa using agree_add x 1 n)
  intro y hy
  rcases split_ball hy with hu|hu
  · obtain ⟨b,⟨hb,hby⟩,huq⟩ := us y hu
    refine ⟨b,⟨mem_union_left _ hb,hby⟩,fun z hz => huq z ⟨?_,hz.2⟩⟩
    exact (mem_union.mp hz.1).resolve_right (fun hzt =>
      child_disjoint hu (st z hzt y hz.2))
  obtain ⟨b,⟨hb,hby⟩,huq⟩ := ut y hu
  refine ⟨b,⟨mem_union_right _ hb,hby⟩,fun z hz => huq z ⟨?_,hz.2⟩⟩
  exact (mem_union.mp hz.1).resolve_left (fun hzs =>
    child_disjoint (ss z hzs y hz.2) hu)

/-- A disjoint partition of all 2-adic parameters. Each critical point
centers a unique exceptional ball. Everything else in a terminal ball
is regular. Uniformity on any chart is `Zoom.avg_eq`. -/
theorem parameter_balls (hf : 0 < f.natDegree) :
    ∃ s : Finset (ℕ × R), (∀ b ∈ s, Tile f b) ∧
      (∀ y, ∃! b, b ∈ s ∧ Agree b.1 y b.2) ∧
      (∀ a ∈ Critical f, ∃! K, (K,a) ∈ s ∧ ∃ c e, Charts f a K c e) := by
  have hh : Tiled f 0 0 := by
    apply subdivision _ (fun _ _ => tile_union) (tile_here hf)
    intro n x y h ht
    obtain ⟨s,hs,ss,us⟩ := ht
    exact ⟨s,hs,fun b hb z hz => (ss b hb z hz).trans h,fun z hz =>
      us z (hz.trans h.symm)⟩
  obtain ⟨s,hs,-,hu⟩ := hh
  refine ⟨s,hs,fun y => hu y (agree_zero _ _),?_⟩
  intro a ha
  obtain ⟨⟨n,x⟩,⟨hb,hx⟩,hn⟩ := hu a (agree_zero _ _)
  rcases hs _ hb with h|⟨-,c,e,hce⟩
  · exact False.elim (h.1 a hx ha)
  have he : a = x := by
    by_contra h
    exact hce.isolation hx h ha
  subst x
  exact ⟨n,⟨hb,c,e,hce⟩,fun m hm =>
    congrArg Prod.fst (hn (m,a) ⟨hm.1,Agree.refl _ _⟩)⟩

end

end Collatz.Local
