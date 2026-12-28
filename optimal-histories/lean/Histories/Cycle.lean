module

public import Histories.Component

/-! One cycle, one contribution. The base can be anywhere in its component. The return used in the mass formula is the least positive return. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

variable {i : ℤ} {c : ℝ}

lemma Returns.energy (h : Returns x m r) (hn : m ≤ n) :
    cost (n+r) x = cost n x + cost r (U^[m] x) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show m+d+r=m+r+d by omega,cost_add (m+r),h.eq,cost_add,cost_add]
  ring

theorem Returns.floor_shift (hr : Returns x m r) (hx : x%2 = 1) (i : ℤ) :
    floorAt x (i+r) = floorAt x i + cost r (U^[m] x) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (floor_eventual hx (i+r))
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := ((floor_eventual hx i).and
    ((eventually_ge_atTop m).and ((eventually_ge_atTop N).and
      (eventually_ge_atTop i.toNat)))).exists
  let k := ((n:ℤ)-i).toNat
  rw [← h₁ k (by unfold k; omega),← hN (n+r) (by omega) k (by unfold k; omega),
    (hr.later h₂).eq,hr.energy h₂]
  ring

lemma Returns.share_period (hr : Returns x m r) (hx : x%2 = 1) (i : ℤ) :
    share x (i+r) = share x i := by
  rw [share,share,show i+r+1=i+1+r by omega,hr.floor_shift hx,hr.floor_shift hx]
  ring

theorem Returns.point_shift (hr : Returns x m r) :
    Point x (i+r) z (c + cost r (U^[m] x)) ↔ Point x i z c := by
  constructor
  · intro h
    obtain ⟨n,⟨k,hk,he,hc⟩,hn⟩ := (h.eventually.and (eventually_ge_atTop (m+r))).exists
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
    rw [Nat.add_comm r a] at he hc
    have ha : m ≤ a := by omega
    rw [(hr.later ha).eq] at he
    rw [hr.energy ha] at hc
    exact ⟨h.1,a,k,by omega,he,by linarith only [hc]⟩
  intro h
  obtain ⟨n,⟨k,hk,he,hc⟩,hn⟩ := (h.eventually.and (eventually_ge_atTop m)).exists
  exact ⟨h.1,n+r,k,by omega,(hr.later hn).eq.trans he,by
    rw [hr.energy hn]; linarith only [hc]⟩

lemma Returns.covers (hr : Returns x 0 r) (hz : z%2 = 1) (hm : Meets x z) :
    ∃ j < r, Source x (0+j) z := by
  obtain ⟨n,k,he⟩ := hm
  let d := r*k-k
  have hk : k+d = r*k := Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hr.1)
  have hp : IsPeriodicPt U r x := hr.2
  have hf : U^[k+d] x = x := hk.symm ▸ (show U^[r*k] x=x from hp.mul_const _)
  let j := (n+d)%r
  have h : U^[j+(k+d)] x = U^[k+d] z := by
    rw [Nat.add_comm,it_add,hf]
    exact (hp.iterate_mod_apply (n+d)).trans (extend_meet he d)
  exact ⟨j,Nat.mod_lt _ hr.1,_,hz,j+(k+d),k+d,by omega,h,rfl⟩

lemma cycle_single (hx : x ∈ periodicPts U)
    (ha : a < minimalPeriod U x) (hb : b < minimalPeriod U x)
    (pa : Source x (0+a) z) (pb : Source x (0+b) z) : a = b := by
  obtain ⟨_,_,n,k,hi,he,_⟩ := pa
  obtain ⟨_,_,m,j,hl,hf,_⟩ := pb
  have h₀ : U^[a+(k+j)] x = U^[b+(k+j)] x := by
    rw [show a+(k+j)=n+j by omega,show b+(k+j)=m+k by omega,extend_meet he,
      extend_meet hf,Nat.add_comm k]
  have hr := minimalPeriod_apply_iterate hx (k+j)
  rw [← hr] at ha hb
  rw [iterate_add_apply U a,iterate_add_apply U b] at h₀
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp h₀

theorem cycle_sum (hx : x%2 = 1) (hp : x ∈ periodicPts U) :
    component x = cost (minimalPeriod U x) x := by
  have hr : Returns x 0 (minimalPeriod U x) :=
    ⟨minimalPeriod_pos_of_mem_periodicPts hp,isPeriodicPt_minimalPeriod U x⟩
  have h : floorAt x (0+(minimalPeriod U x:ℤ)) - floorAt x 0 = cost (minimalPeriod U x) x := by
    rw [hr.floor_shift hx,iterate_zero_apply,add_sub_cancel_left]
  rw [← h]
  apply le_antisymm
  · apply (part_sum x).tsum_le_of_sum_le
    exact fun S => finite_coverage hx (fun _ _ hm hz => hr.covers hz.odd hm)
  exact interval_lower hx (fun _ _ _ ha hb => cycle_single hp ha hb)

theorem cycle_recovery (hx : x%2 = 1) (hp : U^[m] x ∈ periodicPts U) :
    component x = dur (period x) (U^[m] x) * log 2 - period x * log 3 := by
  rw [(meets_iter m x).component_eq,cycle_sum (odd_iter hx m) hp,period_at hp,
    energy_clock (odd_iter hx m),iterate_minimalPeriod,sub_self,zero_add]

lemma component_positive_cycle (hx : x%2 = 1) (hc : Cyclic x) : 0 < component x := by
  obtain ⟨m,hm⟩ := hc
  rw [(meets_iter m x).component_eq,cycle_sum (odd_iter hx m) hm]
  exact cost_pos (odd_iter hx m) (minimalPeriod_pos_of_mem_periodicPts hm)

end
end Collatz.Histories
