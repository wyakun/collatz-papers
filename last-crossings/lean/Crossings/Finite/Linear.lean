module
public import Crossings.Finite.Speed

/-! The three-term obstruction on a shadow interval.
The coefficient of the selected state is exactly one, so specializing
a common parameter can never make the polynomial identically zero. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {k x N i : ℕ} {C : Format} {h : ℝ} {B : Finset ℂ}

structure FullFormat (C : Format) : Prop where
  degree : 0 < C.d
  terms : 3 ≤ C.M
  two : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ C.P
  three : (⟨3,Nat.prime_three⟩ : Nat.Primes) ∈ C.P

theorem FullFormat.primes (a : FullFormat C) (i u : ℕ) :
    ∃ e : C.P → ℤ, (∏ p : C.P, ((p.val.val : ℕ) : ℂ) ^ e p) =
      (3:ℂ)^u / (2:ℂ)^i := by
  let p₂ : C.P := ⟨_,a.two⟩
  let p₃ : C.P := ⟨_,a.three⟩
  have ne : p₂ ≠ p₃ := by
    intro e
    have : (2:ℕ) = 3 := congrArg (fun p : C.P => p.val.val) e
    contradiction
  let e (p : C.P) : ℤ := if p=p₂ then -(i:ℤ) else if p=p₃ then (u:ℤ) else 0
  refine ⟨e,?_⟩
  rw [← prod_subset (s₁:={p₂,p₃}) (subset_univ _) (by
    intro p _ hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    simp [e,hp.1,hp.2])]
  rw [prod_insert (by simpa using ne),prod_singleton]
  have p2 : p₂.val.val = 2 := rfl
  have p3 : p₃.val.val = 3 := rfl
  simp [e,p2,p3,ne.symm,div_eq_mul_inv,mul_comm]

theorem FullFormat.linear (a : FullFormat C) {c : ℚ} (hc : ratHeight c ≤ h)
    {b : ℂ} (hb : b ∈ B) (l : Fin k) (i u : ℕ) :
    ∃ T : Test C.d C.M C.P (Fin k), T.admits B h ∧ ∀ Y, T.value Y =
      Y l - (3:ℂ)^u / (2:ℂ)^i * b - c := by
  obtain ⟨e,he⟩ := a.primes i u
  have hM := a.terms
  let j₀ : Fin C.M := ⟨0,by omega⟩
  let j₁ : Fin C.M := ⟨1,by omega⟩
  let j₂ : Fin C.M := ⟨2,by omega⟩
  let t : Fin C.d := ⟨0,a.degree⟩
  have n01 : j₀ ≠ j₁ := by simp [j₀,j₁]
  have n02 : j₀ ≠ j₂ := by simp [j₀,j₂]
  have n12 : j₁ ≠ j₂ := by simp [j₁,j₂]
  let T : Test C.d C.M C.P (Fin k) := {
    c := fun j => if j=j₀ then 1 else if j=j₁ then -1 else if j=j₂ then -c else 0
    exp := fun j => if j=j₁ then e else 0
    par := fun j r => if j=j₁ ∧ r=t then b else 1
    var := fun j r => if j=j₀ ∧ r=t then some l else none }
  have hp := (Arithmetic.ht_nonneg c).trans hc
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · intro j
    dsimp [T]
    split_ifs <;> simp [hp,hc]
  · intro j r
    dsimp [T]
    split_ifs <;> simp [hb]
  · intro Y
    unfold Test.value
    rw [← sum_subset (s₁:={j₀,j₁,j₂}) (subset_univ _) (by
      intro j _ hj
      simp only [mem_insert,mem_singleton,not_or] at hj
      simp [T,hj.1,hj.2.1,hj.2.2])]
    rw [sum_insert (by simp [n01,n02]), sum_insert (by simpa using n12),sum_singleton]
    have vp : (∏ r, (if r=t then some l else none).elim (1:ℂ) Y) = Y l := by
      simp [apply_ite (fun z => Option.elim z (1:ℂ) Y)]
    simp only [T,n01,n02,n12,n01.symm,n02.symm,n12.symm,ite_true,ite_false,
      eq_self,true_and,false_and,Pi.zero_apply,Rat.cast_one,Rat.cast_neg,
      zpow_zero,prod_const_one,Option.elim_none,vp,he]
    simp
    ring

theorem FullFormat.bad_along (a : FullFormat C) (Y : Fin k → ℂ) (l : Fin k)
    {b : ℚ} (hb : (b:ℂ) ∈ B) (hy : Y l = (step^[i] x : ℂ))
    (hc : ratHeight (along x (-b) i) ≤ h) :
    Bad C.d C.M C.P B h Y := by
  obtain ⟨T,adm,ev⟩ := a.linear hc hb l i (ones (word i x))
  refine ⟨T,adm,?_,?_⟩
  · rw [ev,hy,along]
    push_cast
    ring
  · refine ⟨fun _ => 1 + (3:ℂ)^ones (word i x) / (2:ℂ)^i * b + along x (-b) i,?_⟩
    rw [ev]
    convert (one_ne_zero : (1:ℂ) ≠ 0) using 1
    ring

def blocked (x N : ℕ) (a b β : ℝ) (B : Finset ℂ) : Finset ℕ :=
  (levels a b).filter (fun m => ∃ z : ℚ, (z:ℂ) ∈ B ∧
    ratHeight (along x (-z) (hits x N m)) ≤ β*N)

theorem exactCount_le_unblocked (k : ℕ) (f : FullFormat C) (x N : ℕ)
    (a b β : ℝ) (B : Finset ℂ) :
    exactCount k C B x N a b β ≤ ((levels a b).card - (blocked x N a b β B).card)^k := by
  have s : blocked x N a b β B ⊆ levels a b := filter_subset _ _
  rw [← Finset.card_sdiff_of_subset s,← card_tuples]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨h,ex⟩ := mem_filter.mp hv
  apply mem_tuples.mpr
  intro l
  refine mem_sdiff.mpr ⟨mem_tuples.mp h l,?_⟩
  intro hm
  obtain ⟨_,z,hz,hc⟩ := mem_filter.mp hm
  exact ex.2.2 (f.bad_along _ l hz rfl hc)

open MeasureTheory

/-- Every moving grid point converging to a continuity level of the
component is excluded by the same sequence of parameters z. -/
theorem blocked_stable {U : Ultrafilter ℕ} {x N m : ℕ → ℕ}
    {W : Window U (size N) N x} {z : ℕ → ℚ} {A D h β : ℝ} {a b : ℕ → ℝ}
    {B : ℕ → Finset ℂ} (lo : Ends U N a A) (hi : Ends U N b D)
    (pb : 0 < β) (mem : h ∈ Set.Ioo A D) (band : h ∈ W.band)
    (c : ContinuousAt W.q h) (hz : ShadowValue W h z)
    (hb : ∀ᶠ n in (U : Filter ℕ), (z n:ℂ) ∈ B n)
    (lim : Lim U (scale N) m h) :
    ∀ᶠ n in (U : Filter ℕ), m n ∈ blocked (x n) (N n) (a n) (b n) β (B n) := by
  have date : Lim U (size N) (fun n => hits (x n) (N n) (m n)) (W.q h) :=
    W.last_lim band c (level_lim lim)
  have small := hz.actual date (W.scale_lim β) pb
  filter_upwards [small,hb,level_inside W lo hi (tendsto_const_nhds (x:=(0:ℝ))) mem lim]
    with n hs hn hl
  exact mem_filter.mpr ⟨hl.1,z n,hn,hs⟩


end Finite
end Crossings
