module
public import Crossings.Finite.Linear

/-! Signed prime factors and single-parameter tests on periodic tails. -/
@[expose] public section
noncomputable section
namespace Crossings.Tail
open Crossings.Finite Finset Function Filter
open scoped Classical Topology

variable {C : Format} {h : ℝ} {B : Finset ℂ} {k : ℕ}

/-- A coefficient composed of arbitrary integer powers of primes in the list. -/
def Power (C : Format) (y : ℂ) : Prop :=
  ∃ e : C.P → ℤ, (∏ p : C.P, ((p.val.val : ℕ) : ℂ) ^ e p) = y

theorem power_one (C : Format) : Power C 1 := ⟨0,by simp⟩

theorem prime_ne (p : C.P) : ((p.val.val : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr p.val.prop.ne_zero

theorem Power.mul {x y : ℂ} (hx : Power C x) (hy : Power C y) : Power C (x*y) := by
  obtain ⟨e,rfl⟩ := hx
  obtain ⟨f,rfl⟩ := hy
  refine ⟨fun p => e p + f p, ?_⟩
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun p _ => zpow_add₀ (prime_ne p) _ _

theorem Power.div {x y : ℂ} (hx : Power C x) (hy : Power C y) : Power C (x/y) := by
  obtain ⟨e,rfl⟩ := hx
  obtain ⟨f,rfl⟩ := hy
  refine ⟨fun p => e p - f p, ?_⟩
  rw [← prod_div_distrib]
  exact prod_congr rfl fun p _ => zpow_sub₀ (prime_ne p) _ _

theorem power_prime (p : C.P) : Power C p.val.val := by
  exact ⟨fun q => if q=p then 1 else 0, by
    rw [prod_eq_single p]
    · simp
    · intro q _ ne
      simp [ne]
    · simp⟩

theorem power_nat {n : ℕ} (hn : 0 < n)
    (hP : ∀ p : Nat.Primes, p.val ∣ n → p ∈ C.P) : Power C n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n = 1
    · simpa [e] using power_one C
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd e
    have hpm := hP ⟨p,hp⟩ hd
    obtain ⟨m,rfl⟩ := hd
    have hm := Nat.pos_of_mul_pos_left hn
    have lt : m < p*m := (one_mul m).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hm)
    rw [Nat.cast_mul]
    exact (power_prime (C:=C) ⟨_,hpm⟩).mul
      (ih m lt hm fun q hq => hP q (dvd_mul_of_dvd_right hq _))

/-- Zero phases are permitted. Every other phase must be supported on the prime list. -/
def Supported (C : Format) (r : ℚ) : Prop :=
  r ≠ 0 → ∀ p : Nat.Primes, p.val ∣ r.num.natAbs ∨ p.val ∣ r.den → p ∈ C.P

/-- A rational offset representable using the listed primes and a coefficient of height ≤ h. -/
def Offset (C : Format) (h : ℝ) (r : ℚ) : Prop :=
  ∃ c : ℚ, ratHeight c ≤ h ∧ ∃ y : ℂ, Power C y ∧ (c:ℂ)*y = r

theorem offset_height {r : ℚ} (hr : ratHeight r ≤ h) (C : Format) : Offset C h r :=
  ⟨r, hr, 1, power_one C, mul_one _⟩

theorem Supported.offset {r : ℚ} (hr : Supported C r) (hh : 0 ≤ h) : Offset C h r := by
  by_cases nz : r = 0
  · exact offset_height (by simpa [nz] using hh) _
  have hp := power_nat (C:=C) (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr nz))
    (fun p h => hr nz p (.inl h))
  have hq := power_nat (C:=C) r.den_pos (fun p h => hr nz p (.inr h))
  have eq : (r:ℂ) = (r.num : ℂ) / (r.den : ℂ) := by
    exact_mod_cast (Rat.num_div_den r).symm
  have hn := Int.natCast_natAbs r.num
  by_cases hs : 0 ≤ r.num
  · refine ⟨1, by simpa using hh, _, hp.div hq, ?_⟩
    have a : (r.num.natAbs : ℂ) = r.num := by
      simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n:ℂ)) (Int.natAbs_of_nonneg hs)
    simp [eq, a]
  · refine ⟨-1, by simpa using hh, _, hp.div hq, ?_⟩
    rw [abs_of_neg (lt_of_not_ge hs)] at hn
    have a : (r.num.natAbs : ℂ) = -r.num := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun n : ℤ => (n:ℂ)) hn
    simp [eq, a, neg_div]

/-- Generalized three-term test. The parameter can be absent, and both
constant terms may contain signed powers of the listed primes. -/
theorem linear (f : FullFormat C) {u b : ℂ} (hu : Power C u)
    (hb : b = 1 ∨ b ∈ B) {r : ℚ} (hr : Offset C h r) (l : Fin k) :
    ∃ T : Test C.d C.M C.P (Fin k), T.admits B h ∧ ∀ Y,
      T.value Y = Y l - u*b - r := by
  obtain ⟨e,rfl⟩ := hu
  obtain ⟨c,hc,y,⟨d,rfl⟩,eq⟩ := hr
  have hM := f.terms
  let j₀ : Fin C.M := ⟨0,by omega⟩
  let j₁ : Fin C.M := ⟨1,by omega⟩
  let j₂ : Fin C.M := ⟨2,by omega⟩
  let t : Fin C.d := ⟨0,f.degree⟩
  have n01 : j₀ ≠ j₁ := by simp [j₀,j₁]
  have n02 : j₀ ≠ j₂ := by simp [j₀,j₂]
  have n12 : j₁ ≠ j₂ := by simp [j₁,j₂]
  let T : Test C.d C.M C.P (Fin k) := {
    c := fun j => if j=j₀ then 1 else if j=j₁ then -1 else if j=j₂ then -c else 0
    exp := fun j => if j=j₁ then e else if j=j₂ then d else 0
    par := fun j s => if j=j₁ ∧ s=t then b else 1
    var := fun j s => if j=j₀ ∧ s=t then some l else none }
  have hp := (Arithmetic.ht_nonneg c).trans hc
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · intro j
    dsimp [T]
    split_ifs <;> simp [hp,hc]
  · intro j s
    dsimp [T]
    split_ifs
    · exact hb
    · exact .inl rfl
  · intro Y
    unfold Test.value
    rw [← sum_subset (s₁:={j₀,j₁,j₂}) (subset_univ _) (by
      intro j _ hj
      simp only [mem_insert,mem_singleton,not_or] at hj
      simp [T,hj.1,hj.2.1,hj.2.2])]
    rw [sum_insert (by simp [n01,n02]), sum_insert (by simpa using n12),sum_singleton]
    have vp : (∏ s, (if s=t then some l else none).elim (1:ℂ) Y) = Y l := by
      simp [apply_ite (fun z => Option.elim z (1:ℂ) Y)]
    simp only [T,n01,n02,n12,n01.symm,n02.symm,n12.symm,ite_true,ite_false,
      eq_self,true_and,false_and,Pi.zero_apply,Rat.cast_one,Rat.cast_neg,
      zpow_zero,prod_const_one,Option.elim_none,vp]
    rw [← eq]
    simp
    ring

theorem bad (f : FullFormat C) {u b : ℂ} (hu : Power C u)
    (hb : b = 1 ∨ b ∈ B) {r : ℚ} (hr : Offset C h r)
    (Y : Fin k → ℂ) (l : Fin k) (hy : Y l = u*b + r) :
    Bad C.d C.M C.P B h Y := by
  obtain ⟨T,adm,ev⟩ := linear f hu hb hr l
  refine ⟨T,adm,?_,?_⟩
  · rw [ev,hy]
    ring
  · refine ⟨fun _ => 1 + u*b + r,?_⟩
    rw [ev]
    convert (one_ne_zero : (1:ℂ) ≠ 0) using 1
    ring

/-- A common list of parameters describes every state on the tail beginning at time j. -/
def Obstruction (C : Format) (B : Finset ℂ) (h : ℝ) (x N j : ℕ) : Prop :=
  ∀ i, j ≤ i → i < N → ∃ u b : ℂ, Power C u ∧ (b = 1 ∨ b ∈ B) ∧
    ∃ r : ℚ, Offset C h r ∧ (step^[i] x : ℂ) = u*b + r

theorem exactCount_cut (k : ℕ) (f : FullFormat C)
    {x N j : ℕ} {a b β t : ℝ}
    (band : Band x N a b) (hj : j ≤ N) (cut : bits (step^[j] x) ≤ t)
    (obs : Obstruction C B (β*N) x N j) :
    exactCount k C B x N a b β ≤ (levels a t).card^k := by
  rw [← card_tuples]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨h,ex⟩ := mem_filter.mp hv
  apply mem_tuples.mpr
  intro l
  obtain ⟨lo,hi⟩ := mem_levels.mp (mem_tuples.mp h l)
  refine mem_levels.mpr ⟨lo,?_⟩
  by_contra! ht
  have ha := band.1.trans lo.le
  have hu := hi.trans_le band.2.2
  have hj' : j ≤ hits x N (v l) := (hits_spec ha).2 ⟨hj, cut.trans ht⟩
  obtain ⟨u,b,hp,hb,r,hr,e⟩ := obs _ hj' (hits_lt ha hu)
  exact ex.2.2 (bad f hp hb hr _ l e)

end Crossings.Tail
