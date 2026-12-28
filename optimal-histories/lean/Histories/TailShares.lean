module

public import Histories.EndpointLimits

/-! In an escaping component, the first positive phase from i onward
selects a permanent winner whose forward energy realizes the whole
tail of shares. A first positive phase on the entire line exists
exactly when the component supremum is attained. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}


open scoped Topology

variable {i j : ℤ}

theorem tail_shares (hx : x%2=1) (he : Escapes x) (i : ℤ) :
    HasSum (fun k : ℕ => share x (i+k)) (infinityCost x - floorAt x i) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => share_nn hx (i+k)) _).mpr
  have ha : Tendsto (fun n : ℕ => i+(n:ℤ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b-i).toNat] with n hn
    omega
  simp only [interval_sum]
  exact ((phase_limit_finite hx he).comp ha).sub_const _

/-- There is a first strict rise after any specified lower cutoff. -/
lemma next_share (hx : x%2=1) (he : Escapes x) (i : ℤ) :
    ∃ j ≥ i, 0 < share x j ∧ floorAt x j = floorAt x i ∧
      ∀ l, i ≤ l → l < j → share x l = 0 := by
  have h : ∃ k : ℕ, floorAt x i < floorAt x (i+k+1) := by
    obtain ⟨m,hm⟩ := above_phase hx ((below_iff hx he _).mpr (floor_below_roof hx he i))
    exact ⟨m+(-i).toNat,hm (by omega) _ (floor_least hx _).1⟩
  let a := Nat.find h
  have h₁ : floorAt x i < floorAt x (i+a+1) := Nat.find_spec h
  have h₂ : floorAt x (i+a) = floorAt x i := by
    refine le_antisymm ?_ (floor_mono hx (by omega))
    by_cases ha : a = 0
    · simp [ha]
    have hs : a-1 < Nat.find h := by change a-1 < a; omega
    have ht : ¬floorAt x i < floorAt x (i+((a-1:ℕ):ℤ)+1) := Nat.find_min h hs
    rw [show i+((a-1:ℕ):ℤ)+1=i+a by omega] at ht
    exact le_of_not_gt ht
  refine ⟨i+a,by omega,by rw [share,h₂]; exact sub_pos.mpr h₁,h₂,?_⟩
  intro l hl hu
  apply sub_eq_zero.mpr
  exact le_antisymm ((floor_mono hx (show l+1 ≤ i+a by omega)).trans
    (h₂.le.trans (floor_mono hx hl))) (floor_mono hx (by omega))

lemma energy_floor (hx : x%2=1) (he : Escapes x) (hz : Permanent z)
    (hp : Source x i z) : infinityCost z = infinityCost x - floorAt x i := by
  obtain ⟨c,hc⟩ := hp
  rw [← (permanent_point hx hz hc).1,hc.escape_eq hx he]
  ring

def tailEnergies (x : ℕ) (i : ℤ) : Set ℝ :=
  {e | ∃ j ≥ i, ∃ z, Source x j z ∧ infinityCost z = e}

theorem tail_max (hx : x%2=1) (he : Escapes x) (i : ℤ) :
    ∃ j ≥ i, 0 < share x j ∧ (∀ l, i ≤ l → l < j → share x l = 0) ∧
      ∃ z, Permanent z ∧ Source x j z ∧
        HasSum (fun k : ℕ => share x (i+k)) (infinityCost z) ∧
        IsGreatest (tailEnergies x i) (infinityCost z) := by
  obtain ⟨j,hj,hs,hq,hl⟩ := next_share hx he i
  obtain ⟨z,hz,hp⟩ := share_winner hx hs
  have ht := energy_floor hx he hz hp
  rw [hq] at ht
  refine ⟨j,hj,hs,hl,z,hz,hp,by rw [ht]; exact tail_shares hx he i,
    ⟨j,hj,z,hp,rfl⟩,?_⟩
  rintro _ ⟨l,hli,u,⟨c,hc⟩,rfl⟩
  have hh := (floor_least hx i).2 (show c ∈ future x i from ⟨l,hli,u,hc⟩)
  linarith only [ht,hh,hc.escape_eq hx he]

lemma winner_dominates (hx : x%2=1) (he : Escapes x) (hz : z%2=1) (hm : Meets x z) :
    ∃ u, Permanent u ∧ Meets x u ∧ infinityCost z ≤ infinityCost u := by
  obtain ⟨i,hp⟩ := hm.source hz
  obtain ⟨_,_,_,_,u,hu,hs,_,hg⟩ := tail_max hx he i
  exact ⟨u,hu,hs.meets,hg.2 ⟨i,le_rfl,z,hp,rfl⟩⟩

theorem winner_lub (hx : x%2=1) (he : Escapes x) :
    IsLUB {e | ∃ z, Permanent z ∧ Meets x z ∧ infinityCost z = e} (component x) := by
  constructor
  · rintro _ ⟨z,hz,hm,rfl⟩
    exact (escaping_lub hx he).1 ⟨z,hz.odd,hm,rfl⟩
  intro b hb
  apply (escaping_lub hx he).2
  rintro _ ⟨z,hz,hm,rfl⟩
  obtain ⟨u,hu,hs,hle⟩ := winner_dominates hx he hz hm
  exact hle.trans (hb ⟨u,hu,hs,rfl⟩)

lemma strict_energy (hx : x%2=1) (he : Escapes x) (hz : Permanent z) (hu : Permanent u)
    (hi : Source x i z) (hj : Source x j u) (h : i < j) :
    infinityCost u < infinityCost z := by
  have hs : 0 < share x i := (phase_rule hx i).mpr
    ⟨z,⟨hz,hi⟩,fun _ hv => winner_unique hx hv.1 hv.2 hz hi⟩
  rw [energy_floor hx he hu hj,energy_floor hx he hz hi,sub_lt_sub_iff_left]
  exact (sub_pos.mp hs).trans_le (floor_mono hx (by omega))

theorem attained_iff_first (hx : x%2=1) (he : Escapes x) :
    component x ∈ orbitEnergies x ↔ ∃ i : ℤ, IsLeast {j | 0 < share x j} i := by
  constructor
  · rintro ⟨z,hz,hm,heq⟩
    obtain ⟨u,hu,hs,hzu⟩ := winner_dominates hx he hz hm
    obtain ⟨i,hi⟩ := hs.source hu.odd
    refine ⟨i,show 0 < share x i from (phase_mass hx hu hi) ▸ atom_positive.mpr hu,?_⟩
    intro j hj
    by_contra! h
    obtain ⟨v,hv,hj'⟩ := share_winner hx (show 0 < share x j from hj)
    have ha := (escaping_lub hx he).1 (show infinityCost v ∈ orbitEnergies x from
      ⟨v,hv.odd,hj'.meets,rfl⟩)
    exact (strict_energy hx he hv hu hj' hi h).not_ge (ha.trans (heq.ge.trans hzu))
  rintro ⟨i,hi⟩
  obtain ⟨z,hz,hp⟩ := share_winner hx (show 0 < share x i from hi.1)
  refine ⟨z,hz.odd,hp.meets,le_antisymm ((escaping_lub hx he).1 ⟨z,hz.odd,hp.meets,rfl⟩) ?_⟩
  apply (winner_lub hx he).2
  rintro _ ⟨u,hu,hm,rfl⟩
  obtain ⟨j,hj⟩ := hm.source hu.odd
  have hs : 0 < share x j := by rw [← phase_mass hx hu hj]; exact atom_positive.mpr hu
  rw [energy_floor hx he hu hj,energy_floor hx he hz hp]
  exact sub_le_sub_left (floor_mono hx (hi.2 hs)) _

theorem escape_infinite (hx : x%2=1) (he : Escapes x) :
    {z | Meets x z ∧ Permanent z}.Infinite := by
  intro hf
  let p := fun z (hz : z ∈ {u | Meets x u ∧ Permanent u}) =>
    (show Meets x z ∧ Permanent z from hz).1.source
      (show Meets x z ∧ Permanent z from hz).2.odd
  let phase : ℕ → ℤ := fun z => if h : Meets x z ∧ Permanent z then (p z h).choose else 0
  obtain ⟨m,hm⟩ := (hf.image phase).bddAbove
  obtain ⟨i,hi,_,_,z,hz,hp,_⟩ := tail_max hx he (m+1)
  have hh : Meets x z ∧ Permanent z := ⟨hp.meets,hz⟩
  have hu : phase z ≤ m := hm ⟨z,hh,rfl⟩
  have hf : phase z = i := by
    rw [show phase z = (p z hh).choose from dite_eq_left hh]
    exact he.single (p z hh).choose_spec hp
  omega

end
end Collatz.Histories
