module

public import Histories.Detector
public import Histories.Extrema

/-! A finite test for all record rows on one given cycle. The test
uses the height and the energy of each cycle vertex. No information
about incoming trees is assumed. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}


def turn (x : ℕ) : Finset ℕ :=
  (range (minimalPeriod U x)).image (fun j => U^[j] x)

def Ready (x n : ℕ) : Prop :=
  0 < n ∧ ∀ y ∈ turn x, y ≤ 2*n+1 ∧ Detected n y

lemma mem_turn (hp : x ∈ periodicPts U) : y ∈ turn x ↔ ∃ j, U^[j] x = y := by
  rw [turn,mem_image]
  constructor
  · rintro ⟨j,_,he⟩
    exact ⟨j,he⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,mem_range.mpr (Nat.mod_lt j (minimalPeriod_pos_of_mem_periodicPts hp)),
    (isPeriodicPt_minimalPeriod U x).iterate_mod_apply j⟩

lemma turn_iter (hp : x ∈ periodicPts U) (hy : y ∈ turn x) (k : ℕ) :
    U^[k] y ∈ turn x := by
  obtain ⟨a,rfl⟩ := (mem_turn hp).mp hy
  exact (mem_turn hp).mpr ⟨a+k,it_add _ _ _⟩

lemma turn_odd (hx : x%2=1) (hp : x ∈ periodicPts U) (hy : y ∈ turn x) : y%2=1 := by
  obtain ⟨a,rfl⟩ := (mem_turn hp).mp hy
  exact odd_iter hx a

lemma turn_periodic (hp : x ∈ periodicPts U) (hy : y ∈ turn x) :
    IsPeriodicPt U (minimalPeriod U x) y := by
  obtain ⟨a,rfl⟩ := (mem_turn hp).mp hy
  exact (isPeriodicPt_minimalPeriod U x).apply_iterate a

lemma turn_preimage (hp : x ∈ periodicPts U) (hy : y ∈ turn x) (k : ℕ) :
    ∃ z ∈ turn x, U^[k] z = y := by
  let r := minimalPeriod U x
  have h : k ≤ r*k := Nat.le_mul_of_pos_left _ (minimalPeriod_pos_of_mem_periodicPts hp)
  refine ⟨_,turn_iter hp hy (r*k-k),?_⟩
  rw [← iterate_add_apply,Nat.add_sub_of_le h]
  exact (turn_periodic hp hy).mul_const k

theorem eventually_ready (hx : x%2=1) (hp : x ∈ periodicPts U) :
    ∀ᶠ n in atTop, Ready x n := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ y ∈ turn x, y ≤ n ∧ Detected n (U^[n] y) := by
    apply (eventually_all_finset _).mpr
    intro y hy
    have hc : Cyclic y := ⟨0,mk_mem_periodicPts (minimalPeriod_pos_of_mem_periodicPts hp)
      (turn_periodic hp hy)⟩
    filter_upwards [eventually_ge_atTop y, test_correct (turn_odd hx hp hy)] with n hn ht
    exact ⟨hn,ht.mpr hc⟩
  filter_upwards [eventually_gt_atTop 0,he] with n hn ht
  refine ⟨hn,fun y hy => ?_⟩
  obtain ⟨z,hz,h⟩ := turn_preimage hp hy n
  exact ⟨(ht y hy).1.trans (by omega),h ▸ (ht z hz).2⟩

lemma extend_step (hy : y%2=1) (k : ℕ) :
    value k y + toll y ≤ value (k+1) (U y) := by
  simpa only [show cost 1 y = toll y by rw [cost_succ,cost_zero,iterate_zero_apply,zero_add],
    iterate_one] using extend hy k 1

lemma Ready.next (h : Ready x n) (hx : x%2=1) (hp : x ∈ periodicPts U) :
    Ready x (n+1) := by
  refine ⟨by omega,fun y hy => ?_⟩
  obtain ⟨z,hz,he⟩ := turn_preimage hp hy 1
  change U z = y at he
  subst y
  have ho := turn_odd hx hp hz
  have hb := h.2 z hz
  have hh := (h.2 _ hy).1
  refine ⟨by omega,(detected_iff (odd_part z)).mpr ?_⟩
  rw [cutoff_step]
  exact (add_lt_add_of_lt_of_le ((detected_iff ho).mp hb.2)
    (toll_anti (nat_pos ho) hb.1)).trans_le (extend_step ho _)

theorem Ready.later (h : Ready x n) (hx : x%2=1) (hp : x ∈ periodicPts U)
    (hm : n ≤ m) : Ready x m := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.next hx hp

/-- At a detected endpoint every optimum enters by the cycle edge. -/
lemma last_on_turn (hp : IsPeriodicPt U r y) (hr : 0 < r)
    (hd : Detected n (U y)) (hz : z%2=1) (hk : k ≤ n)
    (he : U^[k] z = U y) (hw : cost k z = value n (U y)) :
    0 < k ∧ U^[k-1] z = y := by
  have hc := (detected_iff (odd_part y)).mp hd
  rw [← hw] at hc
  obtain ⟨a,b,hb,h⟩ := not_simple (x := z) (k := k)
    fun hs => hc.not_ge ((simple_cutoff hz hs).trans (cutoff_monotone hk))
  refine ⟨by omega,(h.later (by omega : a ≤ k-1)).2.eq_of_apply_eq hp h.1 hr ?_⟩
  rw [← iterate_succ_apply' U (k-1) z,show (k-1).succ=k by omega,he]

lemma value_rotation (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n)
    (hy : y ∈ turn x) : value n (U y) = value (n-1) y + toll y := by
  have ho := turn_odd hx hp hy
  obtain ⟨z,k,hz,hk,he,hw⟩ := value_best (odd_part y) n
  have hd := (h.2 _ (turn_iter hp hy 1)).2
  obtain ⟨hk',he'⟩ := last_on_turn (turn_periodic hp hy)
    (minimalPeriod_pos_of_mem_periodicPts hp) hd hz hk he hw
  apply le_antisymm
  · have hh := cost_le hz (show k-1 ≤ n-1 by omega)
    rw [he'] at hh
    rw [← hw,show cost k z = cost (k-1) z + toll (U^[k-1] z) by
      rw [← cost_succ,show k-1+1=k by omega],he']
    exact add_le_add_left hh _
  have hn := h.1
  simpa only [show n-1+1=n by omega] using extend_step ho (n-1)

theorem inc_rotation (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n)
    (hy : y ∈ turn x) : inc (n+1) (U y) = inc n y := by
  rw [inc,inc,value_rotation hx hp (h.next hx hp) hy,Nat.add_sub_cancel,
    value_rotation hx hp h hy]
  ring

theorem factor_rotation (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n)
    (hy : y ∈ turn x) : factor (n+1) (U y) = factor n y := by
  rw [factor_eq (odd_part y),factor_eq (turn_odd hx hp hy),inc_rotation hx hp h hy]

lemma sum_rotate (hp : x ∈ periodicPts U) (f : ℕ → ℝ) :
    ∑ y ∈ turn x, f (U y) = ∑ y ∈ turn x, f y := by
  have hr := minimalPeriod_pos_of_mem_periodicPts hp
  apply sum_bij (fun y _ => U y)
  · exact fun _ hy => turn_iter hp hy 1
  · exact fun _ hy _ hz => (turn_periodic hp hy).eq_of_apply_eq (turn_periodic hp hz) hr hr
  · intro y hy
    obtain ⟨z,hz,he⟩ := turn_preimage hp hy 1
    exact ⟨z,hz,he⟩
  · intros; rfl

lemma turn_total (hx : x%2=1) (hp : x ∈ periodicPts U) :
    ∑ y ∈ turn x, toll y = component x := by
  rw [cycle_sum hx hp,turn,sum_image]
  · rfl
  intro a ha b hb he
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp ha) (mem_range.mp hb)).mp he

/-- The excess over a cycle gap counts only improvements over its
incoming cycle edges. This identity is valid even before detection. -/
theorem turn_excess (hx : x%2=1) (hp : x ∈ periodicPts U) (n : ℕ) :
    (∑ y ∈ turn x, inc (n+1) y) - component x =
      ∑ y ∈ turn x, (value (n+1) (U y) - (value n y + toll y)) := by
  simp only [inc,Nat.add_sub_cancel,sum_sub_distrib,sum_add_distrib,
    sum_rotate hp,turn_total hx hp]
  ring

theorem turn_lower (hx : x%2=1) (hp : x ∈ periodicPts U) (hn : 0 < n) :
    component x ≤ ∑ y ∈ turn x, inc n y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← sub_nonneg,turn_excess hx hp]
  exact sum_nonneg (fun y hy => sub_nonneg.mpr (extend_step (turn_odd hx hp hy) k))

theorem turn_equal (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n) :
    ∑ y ∈ turn x, inc n y = component x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
  rw [← sub_eq_zero,turn_excess hx hp]
  exact sum_eq_zero (fun _ hy => sub_eq_zero.mpr (value_rotation hx hp h hy))

theorem turn_factor_lower (hx : x%2=1) (hp : x ∈ periodicPts U) (hn : 0 < n) :
    exp (component x) ≤ ∏ y ∈ turn x, factor n y := by
  apply (exp_le_exp.mpr (turn_lower hx hp hn)).trans
  rw [Real.exp_sum]
  exact le_of_eq (prod_congr rfl fun y hy => (factor_eq (turn_odd hx hp hy) _).symm)

theorem turn_product (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n) :
    ∏ y ∈ turn x, factor n y = (2:ℝ)^dur (minimalPeriod U x) x / 3^minimalPeriod U x := by
  have he : exp (component x) =
      (2:ℝ)^dur (minimalPeriod U x) x / 3^minimalPeriod U x := by
    rw [cycle_sum hx hp,energy_clock hx,iterate_minimalPeriod,sub_self,zero_add,
      exp_sub,exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
  rw [← he,← turn_equal hx hp h,Real.exp_sum]
  exact prod_congr rfl fun y hy => factor_eq (turn_odd hx hp hy) _

/-- A record on a certified turn continues through the same edge
as the endpoint advances. Its increment stays exactly the same. -/
theorem turn_continue (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n)
    (hw : Win n z) (hy : U^[n] z ∈ turn x) :
    Win (n+1) z ∧ U^[n+1] z ∈ turn x ∧ score (n+1) z = score n z := by
  have he : inc (n+1) (U^[n+1] z) = inc n (U^[n] z) := by
    rw [iterate_succ_apply',inc_rotation hx hp h hy]
  have hw' : Win (n+1) z := by
    refine win_iff.mpr ⟨hw.1,?_,he.symm ▸ hw.pos⟩
    rw [cost_succ,hw.cost_eq,iterate_succ_apply',value_rotation hx hp (h.next hx hp) hy,
        Nat.add_sub_cancel]
  exact ⟨hw',by rw [it_add]; exact turn_iter hp hy 1,by rw [hw'.score_eq,he,hw.score_eq]⟩

theorem turn_permanent (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n)
    (hw : Win n z) (hy : U^[n] z ∈ turn x) :
    Permanent z ∧ atom z = inc n (U^[n] z) := by
  have ha (m : ℕ) (hm : n ≤ m) : Win m z ∧ U^[m] z ∈ turn x ∧ score m z = score n z := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨hw,hy,rfl⟩
    | succ m hm ih =>
      obtain ⟨ha,hb,hc⟩ := turn_continue hx hp (h.later hx hp hm) ih.1 ih.2.1
      exact ⟨ha,hb,hc.trans ih.2.2⟩
  obtain ⟨m,h₁,h₂⟩ := ((eventually_ge_atTop n).and (stable_score z)).exists
  refine ⟨fun k hk => ?_,h₂.symm.trans ((ha m h₁).2.2.trans hw.score_eq)⟩
  rcases le_total n k with h|h
  · exact (ha k h).1
  exact win_prefix_le hw hk h

theorem turn_entered (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n)
    (hm : Meets x z) (hz : Permanent z) : U^[n] z ∈ turn x := by
  have down (k : ℕ) : U^[n+k] z ∈ turn x → U^[n] z ∈ turn x := by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hy
      obtain ⟨y,hy',he⟩ := turn_preimage hp hy 1
      change U y = U^[n+k.succ] z at he
      have hd := ((h.later hx hp (show n ≤ n+k.succ by omega)).2 _ hy).2
      have hw := (hz (n+k.succ) (by omega)).cost_eq
      rw [← he] at hd hw
      have hf := (last_on_turn (turn_periodic hp hy')
        (minimalPeriod_pos_of_mem_periodicPts hp) hd hz.odd le_rfl he.symm hw).2
      apply ih
      rw [show n+k.succ-1=n+k by omega] at hf
      exact hf.symm ▸ hy'
  obtain ⟨a,b,e⟩ := hm
  apply down b
  rw [Nat.add_comm n,← extend_meet e n]
  exact (mem_turn hp).mpr ⟨_,rfl⟩

theorem turn_labels (hx : x%2=1) (hp : x ∈ periodicPts U) (h : Ready x n) (z : ℕ) :
    z ∈ labels n ∧ U^[n] z ∈ turn x ↔ Meets x z ∧ Permanent z := by
  constructor
  · rintro ⟨hz,hy⟩
    obtain ⟨j,hj⟩ := (mem_turn hp).mp hy
    exact ⟨⟨j,n,hj⟩,(turn_permanent hx hp h (mem_labels.mp hz).1 hy).1⟩
  rintro ⟨hm,hz⟩
  have hy := turn_entered hx hp h hm hz
  have ht := (h.2 _ hy).1
  have hb : n < 3^n := Nat.lt_pow_self (by decide)
  exact ⟨mem_labels.mpr ⟨hz n h.1,by omega⟩,hy⟩

theorem turn_card (x : ℕ) : (turn x).card = minimalPeriod U x := by
  rw [turn,card_image_of_injOn,card_range]
  intro a ha b hb he
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp ha) (mem_range.mp hb)).mp he

theorem turn_bound (x n : ℕ) :
    ((labels n).filter (fun z => U^[n] z ∈ turn x)).card ≤ minimalPeriod U x := by
  rw [← turn_card x]
  apply card_le_card_of_injOn (fun z => U^[n] z)
  · exact fun _ hz => (mem_filter.mp hz).2
  exact fun _ hz _ hu => row_unique (mem_labels.mp (mem_filter.mp hz).1).1
    (mem_labels.mp (mem_filter.mp hu).1).1

end
end Collatz.Histories
