module
public import Crossings.Finite.Payment

/-! A counting argument on ordered tuples. A single failing coordinate
is detected after the other coordinates are fixed. The displacement
estimate is uniform in the common parameter list and the moves. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {k s x J : ℕ} {D S : Finset ℕ} {t R A β : ℝ}
    {C : Format} {B : Finset ℂ} {X : ℕ → Point} {p : ℕ → ℕ}

/-- The elementary union bound in real-valued estimates. -/
theorem sum_cover {ι α : Type*} [DecidableEq α] {T : Finset α} {I : Finset ι}
    {f : ι → Finset α} {r : ℝ}
    (sub : T ⊆ I.biUnion f) (size : ∀ i ∈ I, ((f i).card:ℝ) ≤ r) :
    (T.card:ℝ) ≤ I.card * r := by
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  simpa using sum_le_sum size

def swapAt (a : Fin k) (z : (Fin k → ℕ) × ℕ) : (Fin k → ℕ) × ℕ :=
  (update z.1 a z.2,z.1 a)

theorem swapAt_invol (a : Fin k) : Involutive (swapAt a) := by
  rintro ⟨v,i⟩
  simp [swapAt]

theorem slice_count (a : Fin k) (P : (Fin k → ℕ) → Prop)
    (small : ∀ v ∈ tuples k D, ((D.filter fun i => P (update v a i)).card:ℝ) ≤ t) :
    (number k D P : ℝ) * D.card ≤ D.card ^ k * t := by
  let f (v : Fin k → ℕ) := ({v} : Finset (Fin k → ℕ)) ×ˢ (D.filter fun i => P (update v a i))
  let T := ((tuples k D).filter P) ×ˢ D
  have map : Set.MapsTo (swapAt a) ↑T ↑((tuples k D).biUnion f) := by
    rintro ⟨v,i⟩ hi
    obtain ⟨hv,di⟩ := mem_product.mp hi
    obtain ⟨td,pv⟩ := mem_filter.mp hv
    have tv := mem_tuples.mp td
    refine mem_biUnion.mpr ⟨update v a i,mem_tuples.mpr ?_,?_⟩
    · intro j
      by_cases e : j = a
      · simpa only [e,update_self] using di
      · rw [update_of_ne e]
        exact tv j
    · simp [swapAt,f,pv,tv a]
  have h := card_le_card_of_injOn _ map (swapAt_invol a).injective.injOn
  have s : (((tuples k D).biUnion f).card:ℝ) ≤ (tuples k D).card*t := by
    apply sum_cover (Subset.refl _)
    intro v hv
    simpa [f] using small v hv
  rw [card_tuples,Nat.cast_pow] at s
  rw [show (number k D P:ℝ)*D.card = (T.card:ℝ) by simp [number,T]]
  exact (Nat.cast_le.mpr h).trans s

theorem slice_bound (a : Fin k) (P : (Fin k → ℕ) → Prop) (tp : 0 ≤ t)
    (small : ∀ v ∈ tuples k D, ((D.filter fun i => P (update v a i)).card:ℝ) ≤ t) :
    (number k D P : ℝ) ≤ D.card ^ (k-1) * t := by
  obtain h|h := D.eq_empty_or_nonempty
  · have z := number_le k D P
    have hp : 0 < k := Fin.pos a
    rw [h,card_empty,zero_pow hp.ne'] at z
    rw [h,Nat.eq_zero_of_le_zero z,Nat.cast_zero]
    positivity
  have dp : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr h
  apply (mul_le_mul_iff_left₀ dp).mp
  rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel (Fin.pos a)]
  exact slice_count a P small

theorem many_tuples (P : (Fin k → ℕ) → Prop) (F : Fin k → (Fin k → ℕ) → Prop)
    (tp : 0 ≤ t)
    (small : ∀ a v, v ∈ tuples k D → ((D.filter fun i => F a (update v a i)).card:ℝ) ≤ t)
    (fail : ∀ v ∈ tuples k D, ¬ P v → ∃ a, F a v) :
    (D.card:ℝ) ^ k ≤ number k D P + k * (D.card ^ (k-1) * t) := by
  have s : (tuples k D).filter (fun v => ¬ P v) ⊆
      univ.biUnion (fun a => (tuples k D).filter (F a)) := by
    intro v hv
    obtain ⟨tv,ne⟩ := mem_filter.mp hv
    obtain ⟨a,h⟩ := fail v tv ne
    exact mem_biUnion.mpr ⟨a,mem_univ a,mem_filter.mpr ⟨tv,h⟩⟩
  have h := sum_cover s (fun a _ => slice_bound a (F a) tp (small a))
  rw [card_univ,Fintype.card_fin] at h
  have e := congrArg (Nat.cast : ℕ → ℝ) ((tuples k D).card_filter_add_card_filter_not P)
  rw [card_tuples,Nat.cast_add,Nat.cast_pow] at e
  unfold number
  linarith only [h,e]

def closeDates (R : ℝ) (i : ℕ) : Finset ℕ := Finset.Icc (i-⌈2*R⌉₊) (i+⌈2*R⌉₊)

theorem close_size (rp : 0 ≤ R) (i : ℕ) :
    ((closeDates R i).card:ℝ) ≤ 4*R+3 := by
  have u := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*R)
  have v : (closeDates R i).card ≤ 2*⌈2*R⌉₊+1 := by
    rw [closeDates,Nat.card_Icc]
    omega
  have h := Nat.cast_le (α:=ℝ) |>.mpr v
  push_cast at h
  linarith

theorem close_mem {i j : ℕ} (e : |(j:ℝ)-i| ≤ 2*R) : j ∈ closeDates R i := by
  obtain ⟨s,t⟩ := abs_le.mp (e.trans (Nat.le_ceil _))
  rw [closeDates,mem_Icc,tsub_le_iff_right]
  constructor
  · exact_mod_cast (by linarith : (i:ℝ) ≤ j+⌈2*R⌉₊)
  · exact_mod_cast (by linarith : (j:ℝ) ≤ i+⌈2*R⌉₊)

def others (a : Fin k) (v : Fin k → ℕ) (R : ℝ) : Finset ℕ :=
  (univ.erase a).biUnion fun i => closeDates R (v i)

theorem others_size (rp : 0 ≤ R) (a : Fin k) (v : Fin k → ℕ) :
    ((others a v R).card:ℝ) ≤ k*(4*R+3) := by
  have l : ((univ.erase a).card:ℝ) ≤ k := by
    exact_mod_cast (card_le_card (erase_subset a univ)).trans
      (by rw [card_univ,Fintype.card_fin])
  exact (sum_cover (Subset.refl _) (fun _ _ => close_size rp _)).trans
    (mul_le_mul_of_nonneg_right l (by positivity))

theorem augmented_mono {A A' : Finset (Fin k)} {Y : Fin k → Point} (s : A ⊆ A') :
    augmented B C.d Y A ⊆ augmented B C.d Y A' := by
  exact union_subset_union (Subset.refl _) (union_subset_union (Subset.refl _)
    (biUnion_subset_biUnion_of_subset_left _ s))

def alarm (k : ℕ) (C : Format) (B : Finset ℂ) (x : ℕ) (A β R : ℝ)
    (p : ℕ → ℕ) (a : Fin k) (v : Fin k → ℕ) : Prop :=
  v a ∈ others a v R ∨
    flagged k C x A β (augmented B C.d (shortcut x ∘ p ∘ v) (univ.erase a)) (p (v a))

theorem alarm_slice (a : Fin k) (v : Fin k → ℕ) (i : ℕ) :
    alarm k C B x A β R p a (update v a i) ↔
      i ∈ others a v R ∨
      flagged k C x A β (augmented B C.d (shortcut x ∘ p ∘ v) (univ.erase a)) (p i) := by
  have u : others a (update v a i) R = others a v R := by
    exact biUnion_congr rfl (fun _ hj => by rw [update_of_ne (mem_erase.mp hj).1])
  have e : augmented B C.d (shortcut x ∘ p ∘ update v a i) (univ.erase a) =
      augmented B C.d (shortcut x ∘ p ∘ v) (univ.erase a) :=
    augmented_eq (fun _ hj => by simp only [comp_apply,update_of_ne (mem_erase.mp hj).1])
  rw [alarm,update_self,u,e]


/-- The conditions on a family of observation dates supplied by the
shortcut and ordinary clocks. No injectivity of the projection is needed. -/
structure Projects (x J : ℕ) (X : ℕ → Point) (p : ℕ → ℕ)
    (D S : Finset ℕ) (A β R : ℝ) : Prop where
  proj : ∀ i ∈ D, p i ∈ S
  size : ∀ F : Finset ℕ, ((D.filter fun i => p i ∈ F).card:ℝ) ≤ 2 * F.card
  move : ∀ i ∈ D, β * bits (X i).n ≤ R
  height : ∀ i ∈ D, β * bits (X i).n ≤ allowance A β x (p i)
  change : ∀ i ∈ D, ∀ j, Moves J (β * bits (X i).n) i j →
    Jump (allowance A β x (p i)) (shortcut x (p i)) (X j)

theorem Projects.failure (h : Projects x J X p D S A β R) (rp : 0 ≤ R)
    {v : Fin k → ℕ} (ht : v ∈ tuples k D)
    (fail : ¬ Dates C B X J (fun i => β * bits (X i).n) v) :
    ∃ a, alarm k C B x A β R p a v := by
  by_contra! no
  have d := mem_tuples.mp ht
  have separate (a b : Fin k) (e : |(v a:ℝ)-v b| ≤ 2*R) : a = b := by
    by_contra ne
    exact no a (Or.inl (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩,close_mem e⟩))
  apply fail
  refine ⟨fun a b e => separate a b (by rw [e,sub_self,abs_zero]; positivity),?_⟩
  intro j moves
  have dist (i : Fin k) : |(j i:ℝ)-v i| ≤ R := (moves i).2.trans (h.move _ (d i))
  refine ⟨?_,?_⟩
  · intro a b eq
    apply separate
    have u := abs_le.mp (dist a)
    have w := abs_le.mp (dist b)
    rw [eq] at u
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro c low
  by_contra b
  have jmp (i : Fin k) := h.change _ (d i) _ (moves i)
  have co (i : Fin k) := (low i).trans (h.height _ (d i))
  obtain ⟨a,E,ha,ha'⟩ :=
    marker_detect (p:=shortcut x ∘ p ∘ v) (H:=allowance A β x ∘ p ∘ v) jmp co b
  have sub : E ⊆ univ.erase a := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => ha (e ▸ hi),mem_univ _⟩
  exact no a (Or.inr (ha'.mono (augmented_mono (C:=C) sub) le_rfl))

theorem Projects.bound (h : Projects x J X p D S A β R) (rp : 0 ≤ R)
    (b : B.card ≤ s)
    (clean : Clean k (s+(C.d+1)+3*k) C x A β S t) (a : Fin k) (v : Fin k → ℕ) :
    ((D.filter fun i => alarm k C B x A β R p a (update v a i)).card:ℝ)
      ≤ k*(4*R+3) + 2*t := by
  let B' := augmented B C.d (shortcut x ∘ p ∘ v) (univ.erase a)
  let F := S.filter (flagged k C x A β B')
  have size : (F.card:ℝ) ≤ t :=
    clean B' ((augmented_card _ _ _ _).trans (by omega))
  have sub : (D.filter fun i => alarm k C B x A β R p a (update v a i)) ⊆
      others a v R ∪ (D.filter fun i => p i ∈ F) := by
    intro i hi
    obtain ⟨d,f⟩ := mem_filter.mp hi
    rcases (alarm_slice a v i).mp f with left|right
    · exact mem_union.mpr (Or.inl left)
    · exact mem_union.mpr (Or.inr <| mem_filter.mpr
        ⟨d,mem_filter.mpr ⟨h.proj _ d,right⟩⟩)
  apply (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  exact add_le_add (others_size rp a v)
    ((h.size F).trans (mul_le_mul_of_nonneg_left size (by norm_num)))

theorem Projects.count (h : Projects x J X p D S A β R) (rp : 0 ≤ R)
    (tp : 0 ≤ t) (b : B.card ≤ s)
    (clean : Clean k (s+(C.d+1)+3*k) C x A β S t) :
    (D.card:ℝ)^k ≤ scaledCount k C B X J D β +
      k * (D.card ^ (k-1) * (k*(4*R+3)+2*t)) :=
  many_tuples _ (alarm k C B x A β R p) (by positivity)
    (fun a v _ => h.bound rp b clean a v) (fun _ hv => h.failure rp hv)


theorem clean_loss {N : ℕ} {η ε : ℝ} (hk : 0 < k)
    (bp : 0 ≤ β) (le : β ≤ η)
    (ed : (k:ℝ)*2^(k-1)*(23*k+2)*η ≤ ε^k) (big : 1 ≤ η*N)
    (bd : (D.card:ℝ) ≤ 2*N) :
    (k:ℝ) * (D.card ^ (k-1) * (k*(4*(β * (5*N))+3)+2*(η*N))) ≤ (ε*N)^k := by
  have be : β * (5*N) ≤ 5*(η*N) := by
    rw [← mul_assoc,mul_comm β,mul_assoc]
    gcongr
  have e : (k:ℝ)*(4*(β * (5*N))+3)+2*(η*N) ≤ (23*k+2)*(η*N) := by
    rw [add_mul,mul_comm 23 (k:ℝ),mul_assoc (k:ℝ) 23]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) le_rfl
  calc
    _ ≤ (k:ℝ) * ((2*N) ^ (k-1) * ((23*k+2)*(η*N))) := by gcongr
    _ = (k:ℝ)*2^(k-1)*(23*k+2)*η*N^k := by
      rw [show (N:ℝ)^k = (N:ℝ)^(k-1)*N by rw [← pow_succ,Nat.sub_add_cancel hk],mul_pow]
      ring
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right ed (by positivity)

theorem pow_sum_lower {u v : ℝ} (hk : 0 < k) (p : 0 ≤ u) (q : 0 ≤ v) :
    u^k + v^k ≤ (u+v)^k := by
  have e : u^(k-1) ≤ (u+v)^(k-1) := by gcongr; linarith
  have d : v^(k-1) ≤ (u+v)^(k-1) := by gcongr; linarith
  have t := add_le_add (mul_le_mul_of_nonneg_right e p) (mul_le_mul_of_nonneg_right d q)
  rwa [← mul_add,← pow_succ,← pow_succ,← pow_succ,Nat.sub_add_cancel hk] at t

theorem eliminate_loss {a b y : ℝ} (hk : 0 < k) (bp : 0 ≤ b)
    (yp : 0 ≤ y) (l : a^k ≤ y + b^k) :
    (max (a-b) 0)^k ≤ y := by
  rcases le_total a b with e|e
  · rw [max_eq_right (sub_nonpos.mpr e),zero_pow hk.ne']
    exact yp
  · rw [max_eq_left (sub_nonneg.mpr e)]
    have h := pow_sum_lower hk (sub_nonneg.mpr e) bp
    rw [sub_add_cancel] at h
    linarith

def Effective (k s : ℕ) (C : Format) (x N : ℕ) (S : Finset ℕ) (A β ε : ℝ) : Prop :=
  ∀ {J : ℕ} {X : ℕ → Point} {p : ℕ → ℕ} {D : Finset ℕ},
    Projects x J X p D S A β (β * (5*N)) → ∀ {B : Finset ℂ}, B.card ≤ s →
    (max (D.card - ε*N) 0)^k ≤ scaledCount k C B X J D β

/-- The common survivor set for all choices of parameters, samples and
observation clocks. The loss is additive before the kth power. -/
theorem PointLaw.select (law : PointLaw) (b : Clock) {ε ξ : ℝ} (hk : 0 < k)
    (s : ℕ) (C : Format) (ep : 0 < ε) (xi : 0 < ξ) (ap : 0 < A) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ N₀ : ℕ, ∀ {x N a : ℕ} {D : Finset ℕ} {β : ℝ},
      0 < x → N₀ ≤ N → a ≤ N → 0 ≤ β → β ≤ β₀ → (∀ i ∈ D, a ≤ i) →
      D ⊆ range N → Set.InjOn (fun i => step^[i] x) ↑D → (∀ i ∈ D, b.ok x N β i) →
      ∃ S : Finset ℕ, S ⊆ D ∧ Effective k s C x N S A β ε ∧
        mass (b.w x N) (D \ S) ≤ (1+ξ)*levelAt x a + extra (b.w x N) N + ε*N := by
  let K := (k:ℝ)*2^(k-1)*(23*k+2)
  have kp : 0 < K := by unfold K; positivity
  let η := ε^k / K
  have tp : 0 < η := by unfold η; positivity
  obtain ⟨β₀,p,N₀,surv⟩ := law.survivors b k (s+(C.d+1)+3*k) C ep xi ap tp
  refine ⟨min β₀ η,lt_min p tp,max N₀ ⌈1/η⌉₊,?_⟩
  intro x N a D β hx hn an bp le start sub inj ok
  obtain ⟨hn,big⟩ := max_le_iff.mp hn
  obtain ⟨le,small⟩ := le_min_iff.mp le
  obtain ⟨S,hs,clean,m⟩ := surv hx hn an bp le start sub inj ok
  refine ⟨S,hs,?_,m⟩
  intro J X p T proj B hb
  have bound : (T.card:ℝ) ≤ 2 * N := by
    have u := proj.size S
    rw [show (T.filter fun i => p i ∈ S) = T from filter_true_of_mem proj.proj] at u
    have q := (card_le_card (hs.trans sub)).trans (card_range _).le
    exact u.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr q) (by norm_num))
  have e : 1 ≤ η*N := by
    rw [mul_comm]
    exact (div_le_iff₀ tp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr big))
  have d : K*η ≤ ε^k := (mul_div_cancel₀ _ kp.ne').le
  exact eliminate_loss hk (by positivity) (Nat.cast_nonneg _)
    ((proj.count (by positivity) (by positivity) hb clean).trans
      (add_le_add le_rfl (clean_loss hk bp small d e bound)))


end Finite
end Crossings
