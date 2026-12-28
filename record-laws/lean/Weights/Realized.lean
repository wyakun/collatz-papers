module

public import Weights.Cells
public import Weights.Clock
public import Weights.Coding
public import Histories.ClockBound
public import Histories.Predecessor
public import Records.RecordFlow

/-! After a fixed initial segment, every bit of an actual record passes the finite test. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
variable {X y i n S : ℕ} {c : ℝ}

lemma table_double (n y : ℕ) : table (n+1) (2*y) ≤ 2*table (n+1) y := by
  rw [table]
  apply sup'_le
  intro a _
  rw [entry]
  split
  · rename_i ha
    obtain ⟨ho,he⟩ := legal_step ha
    have hb : 2^(a+1)*y = 3*prev (2*y) a+1 := by rw [pow_succ,mul_assoc,he]
    have hu : up (a+1) (table n (prev (2*y) a)) ≤ table (n+1) y := by
      rcases le_or_gt (a+1) (n+3) with hv|hv
      · obtain ⟨hl,hp⟩ := step_legal (Nat.succ_pos _) hb
        apply le_trans _ (entry_le hv y)
        rw [entry,ite_eq_left hl,hp]
      obtain ⟨_,_,_,hk,hp⟩ := table_attains ho n
      exact (big_gap hp hk hv).le.trans (table_floor n (unit_end hb))
    rw [up,pow_succ] at hu
    rw [up]
    convert mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2) using 1
    ring
  exact mul_nonneg (by norm_num) (table_nn _ _)

lemma step_residue (x : ℕ) :
    child (x%modulus) (decide (x%2 = 1)) = T x % modulus := by
  have hm : x%modulus ≡ x [MOD modulus] := Nat.mod_mod _ _
  have hb : half (2*T x) = T x % modulus := by
    simp [half]
  rw [← hb,child]
  apply Grid.half_congr
  by_cases ho : x%2=1
  · simp only [ho,decide_true,ite_true,double_T_odd ho]
    exact (hm.mul_left 3).add_right 1
  simp only [ho,decide_false,Bool.false_eq_true,ite_false,double_T_even
    (show x%2=0 by omega)]
  exact hm

lemma route_bits (X : ℕ) (hi : i ≤ S) :
    route (X%modulus) (bits X S) i = T^[i] X % modulus := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [route,dite_eq_left (show i < S from hi),ih (by omega),iterate_succ_apply']
    exact step_residue _

lemma later (hn : 14 ≤ n) (ha : Starts.retained n c X) (hi : 30 ≤ i) :
    14 ≤ oddCount X i := by
  have hr : Starts.retained 13 c X := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 13 ≤ n)
    exact Starts.retained_prefix (by decide) ha
  have hw : Histories.Win 13 X := retained_iff.mp (by
    exact ⟨hr.1,hr.2.1,hr.2.2.1,by rw [zero_mul]; exact (sub_pos.mpr hr.2.2.1).le⟩)
  have hd : Starts.time 13 X ≤ 29 := Clock.through_thirteen hw le_rfl
  have hh : oddCount X (Starts.time 13 X+1) = 14 := by
    rw [oddCount,(Starts.time_data ha.1 13).2,Starts.odd_at ha.1]
  exact hh.ge.trans (odd_mono _ (by omega))

lemma odd_table (hn : 14 ≤ n) (ha : Starts.retained n c X) (hs : Starts.time n X=S)
    (hi : 30 ≤ i) (hu : i ≤ S) (ho : T^[i] X%2=1) :
    T^[i] X%3 ≠ 0 ∧ table depth (T^[i] X) < (offset X i:ℝ)/2^i := by
  have hl := later hn ha hi
  have ht := Starts.time_eq ha.1 (show oddCount X i=oddCount X i from rfl) ho
  have he := (Starts.time_data ha.1 (oddCount X i)).1
  rw [ht] at he
  have hh : oddCount X i ≤ n := (odd_mono _ (hu.trans_eq hs.symm)).trans_eq
    (Starts.time_data ha.1 n).2
  have hr : Starts.retained (oddCount X i) c X := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
    rw [hk] at ha
    exact Starts.retained_prefix (by omega) ha
  refine ⟨by rw [he]; exact (Histories.unit_iter X (by omega)).2,?_⟩
  have hr' := hr.2.2.1
  rw [Starts.intercept,ht,biasTerm,flow_bits X le_rfl,← he] at hr'
  obtain ⟨_,_,_,hk,hp⟩ := table_attains ho depth
  exact (hp.le_table (by unfold depth at hk; omega)).trans_lt hr'

lemma bit_table (hn : 14 ≤ n) (ha : Starts.retained n c X) (hs : Starts.time n X=S)
    (hi : 30 ≤ i) (hu : i ≤ S) :
    T^[i] X%3 ≠ 0 ∧ table depth (T^[i] X) < (offset X i:ℝ)/2^i := by
  induction hu using Nat.decreasingInduction with
  | self => exact odd_table hn ha hs hi le_rfl (hs ▸ Starts.odd_at ha.1 n)
  | of_succ j h ih =>
    by_cases ho : T^[j] X%2=1
    · exact odd_table hn ha hs hi h.le ho
    have hz : T^[j] X%2=0 := by omega
    have he : 2*T^[j+1] X = T^[j] X := by rw [iterate_succ_apply',double_T_even hz]
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    refine ⟨by omega,?_⟩
    have hd := table_double 12 (T^[j+1] X)
    rw [he] at hd
    apply hd.trans_lt
    rw [offset,pow_succ,ite_eq_left hz] at h₂
    change table (12+1) _ < _ at h₂
    convert mul_lt_mul_of_pos_left h₂ (by norm_num : (0:ℝ)<2) using 1
    ring

lemma realized {w : Bits S} (hn : 14 ≤ n) (ha : actual n c w)
    : ∃ r < modulus, ∀ i, 30 ≤ i → i ≤ S → pass (route r w i) (flow 0 w i) := by
  obtain ⟨hc,X,⟨rfl,hp⟩,hr⟩ := ha
  obtain ⟨hw,hs⟩ := Starts.retained_at (by omega)
    (show actual n c (bits X S) from ⟨hc,X,⟨rfl,hp⟩,hr⟩) hp.end_odd
  refine ⟨X%modulus,Nat.mod_lt _ (by decide),?_⟩
  intro i hi hu
  obtain ⟨hm,he⟩ := bit_table hn hw hs hi hu
  rw [route_bits _ hu,flow_bits _ hu]
  refine ⟨Nat.mod_lt _ (by decide),?_,?_⟩
  · rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ modulus)]
  rw [table_period (show T^[i] X % modulus ≡ T^[i] X [MOD 3^depth] from Nat.mod_mod _ _)]
  exact he

end
end Collatz.Weights
