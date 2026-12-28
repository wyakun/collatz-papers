module

public import Histories.Order
public import Histories.Limits

/-! Exact attainment at late aligned endpoints, stabilization of all coordinates, and the positive-share rule. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

variable {i : ℤ} {c : ℝ}

def Source (x : ℕ) (i : ℤ) (z : ℕ) := ∃ c, Point x i z c

lemma Source.meets (h : Source x i z) : Meets x z := by
  obtain ⟨_,hp⟩ := h
  exact hp.meets

lemma self_point (hx : x%2 = 1) : Point x 0 x 0 :=
  ⟨hx,0,0,by simp,rfl,by simp⟩

lemma from_meeting (hz : z%2 = 1) (h : U^[n] x = U^[k] z) : Source x ((n:ℤ)-k) z :=
  ⟨_,hz,n,k,rfl,h,rfl⟩

lemma Meets.source (h : Meets x z) (hz : z%2 = 1) : ∃ i, Source x i z := by
  obtain ⟨n,k,he⟩ := h
  exact ⟨_,from_meeting hz he⟩

/-- The minimum over all later phases eventually occurs in the actual row. -/
theorem floor_eventual (hx : x%2 = 1) (i : ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℤ)-k = i →
      cost n x - value k (U^[n] x) = floorAt x i := by
  obtain ⟨l,hl,z,hz⟩ := (floor_least hx i).1
  filter_upwards [hz.eventually] with n hn k hk
  obtain ⟨a,ha,he,hc⟩ := hn
  apply le_antisymm
  · have h := cost_le hz.1 (show a ≤ k by omega)
    rw [← he] at h
    linarith only [h,hc]
  obtain ⟨u,b,hu,hb,he',hc'⟩ := value_best (odd_iter hx n) k
  exact (floor_least hx i).2 ⟨(n:ℤ)-b,by omega,u,hu,n,b,rfl,he'.symm,by rw [hc']⟩

theorem inc_eventual (hx : x%2 = 1) (i : ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℤ)-k = i →
      inc k (U^[n] x) = share x i := by
  filter_upwards [floor_eventual hx i,floor_eventual hx (i+1),
    eventually_gt_atTop i.toNat] with n h g hn k hk
  rw [inc,share,← h k hk,← g (k-1) (by omega)]
  ring

theorem permanent_point (hx : x%2 = 1) (hz : Permanent z) (hp : Point x i z c) :
    c = floorAt x i ∧ 0 < share x i := by
  obtain ⟨n,⟨k,hk,he,hc⟩,h,g,hn⟩ := (hp.eventually.and ((floor_eventual hx i).and
    ((inc_eventual hx i).and (eventually_gt_atTop i.toNat)))).exists
  have hw := hz k (by omega)
  rw [← hc,← h k hk,← g k hk,he,hw.cost_eq]
  exact ⟨rfl,hw.pos⟩

theorem from_minimum (hx : x%2 = 1) (hp : Point x i z (floorAt x i))
    (hs : 0 < share x i) : Permanent z := by
  intro m hm
  obtain ⟨n,⟨k,hk,he,hc⟩,h,g,hn⟩ := (hp.eventually.and ((floor_eventual hx i).and
    ((inc_eventual hx i).and (eventually_ge_atTop (i.toNat+m))))).exists
  apply win_prefix_le (m := k) _ hm (by omega)
  rw [win_iff,← he,g k hk]
  exact ⟨hp.1,by linarith only [hc,h k hk],hs⟩

theorem share_winner (hx : x%2 = 1) (hs : 0 < share x i) :
    ∃ z, Permanent z ∧ Source x i z := by
  have he := (share_pos hx i).mp hs
  obtain ⟨z,hz⟩ := (exact_least hx i).1
  refine ⟨z,from_minimum hx ?_ hs,_,hz⟩
  rwa [floor_rec hx i,min_eq_left he.le]

theorem winner_unique (hx : x%2 = 1)
    (hz : Permanent z) (pz : Source x i z) (hu : Permanent u) (pu : Source x i u) :
    z = u := by
  obtain ⟨c,hc⟩ := pz
  obtain ⟨d,hd⟩ := pu
  rw [(permanent_point hx hz hc).1] at hc
  rw [(permanent_point hx hu hd).1] at hd
  exact hc.unique hd

theorem permanent_stable (hx : Permanent x) :
    ∀ᶠ n : ℕ in atTop, score n x = share x 0 := by
  filter_upwards [inc_eventual hx.odd 0,eventually_gt_atTop 0] with n hn h
  exact (hx n h).score_eq.trans (hn n (by omega))

theorem atom_positive : 0 < atom x ↔ Permanent x := by
  refine ⟨permanent_of_atom,fun hx => ?_⟩
  have he : atom x = share x 0 := tendsto_nhds_unique_of_eventuallyEq
    (score_limit x) tendsto_const_nhds (permanent_stable hx)
  rw [he]
  exact (permanent_point hx.odd hx (self_point hx.odd)).2

theorem stable_score (x : ℕ) : ∀ᶠ n : ℕ in atTop, score n x = atom x := by
  by_cases hx : Permanent x
  · have he : atom x = share x 0 := tendsto_nhds_unique_of_eventuallyEq
      (score_limit x) tendsto_const_nhds (permanent_stable hx)
    rw [he]; exact permanent_stable hx
  filter_upwards [eventually_dead hx] with n hn
  rw [score,ite_eq_right hn,atom_zero hx]

theorem stable_mass (x : ℕ) : ∀ᶠ n : ℕ in atTop, mass n x = atom x :=
  (eventually_mass x).and (stable_score x) |>.mono fun _ h => h.1.trans h.2

theorem phase_mass (hx : x%2 = 1) (hz : Permanent z) (hp : Source x i z) :
    atom z = share x i := by
  obtain ⟨c,hc⟩ := hp
  obtain ⟨m,h⟩ := eventually_atTop.mp (stable_score z)
  obtain ⟨n,⟨k,hk,he,_⟩,hg,hn⟩ := (hc.eventually.and
    ((inc_eventual hx i).and (eventually_gt_atTop (i.toNat+m)))).exists
  rw [← h k (by omega),(hz k (by omega)).score_eq,← he,hg k hk]

theorem phase_rule (hx : x%2 = 1) (i : ℤ) :
    0 < share x i ↔ ∃! z, Permanent z ∧ Source x i z := by
  constructor
  · intro h
    obtain ⟨z,hz,hp⟩ := share_winner hx h
    exact ⟨z,⟨hz,hp⟩,fun _ hu => winner_unique hx hu.1 hu.2 hz hp⟩
  rintro ⟨z,⟨hz,hp⟩,_⟩
  rw [← phase_mass hx hz hp]
  exact atom_positive.mpr hz

end
end Collatz.Histories
