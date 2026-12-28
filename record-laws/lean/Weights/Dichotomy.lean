module

public import Weights.Spikes

/-! Passing between completed records and a deterministic time interval, including all intermediate zero bits. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 Histories MeasureTheory
open scoped ENNReal

variable {n m i j : ℕ} {z : Ω}

lemma bits_mono (z : Ω) (h : i ≤ j) :
    count (takeBits i z) ≤ count (takeBits j z) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [take_add,count_append]
  exact Nat.le_add_right _ _

lemma between (hz : z ∈ remains 0) (hi : 0 < i)
    (hl : stamp z i ≤ j) (hr : j ≤ stamp z (i+1)) :
    posAt z (stamp z (i+1))-1 ≤ posAt z j ∧ posAt z j ≤ posAt z (stamp z i)+1 := by
  have hh := (stamp_hit hz le_rfl hi).1.1
  have he := (stamp_hit hz le_rfl (Nat.succ_pos i)).1.1
  have ha := bits_mono z hl
  have hb := bits_mono z hr
  rw [hh] at ha
  rw [he] at hb
  simp only [posAt,level_last,hh,he,Nat.cast_succ]
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl) slope_bias.1.le
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hr) slope_bias.1.le
  have h₃ : (i:ℝ) ≤ count (takeBits j z) := by exact_mod_cast ha
  have h₄ : (count (takeBits j z):ℝ) ≤ i+1 := by exact_mod_cast hb
  constructor <;> linarith

lemma bracket (hz : z ∈ remains 0) (hm : 0 < m) (hl : 3*m^3 ≤ j) (hu : j ≤ 4*m^3) :
    ∃ i, m^3 ≤ i ∧ i+1 ≤ 4*m^3 ∧ stamp z i ≤ j ∧ j ≤ stamp z (i+1) := by
  have ht : 0 < m^3 := by positivity
  have hs := (stamp_range hz le_rfl ht).2
  have he := (stamp_range hz le_rfl (show 0 < 4*m^3 by omega)).1
  have hp : ∃ k, m^3 ≤ k ∧ j ≤ stamp z k := ⟨4*m^3,by omega,hu.trans he⟩
  let k := Nat.find hp
  have hk : m^3 ≤ k ∧ j ≤ stamp z k := Nat.find_spec hp
  have hk' : k ≤ 4*m^3 := Nat.find_min' hp ⟨by omega,hu.trans he⟩
  have ht' : m^3 < k := lt_of_le_of_ne hk.1 (by intro h; rw [← h] at hk; omega)
  have h₀ : ¬(m^3 ≤ k-1 ∧ j ≤ stamp z (k-1)) := Nat.find_min hp (by change k-1 < k; omega)
  refine ⟨k-1,by omega,by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact hk.2

lemma no_spikes (hz : z ∈ remains 0) (h : address z ∉ spikesOften) :
    ∃ N, ∀ n ≥ N, |posAt z (stamp z n)| < width/8 * third (bitLog (stamp z n+1)) := by
  unfold spikesOften at h
  simp only [Set.mem_ofPred_eq] at h
  push Not at h
  obtain ⟨N,hN⟩ := h
  refine ⟨N+1,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  obtain ⟨x,hx,hd,hx'⟩ := hit_label hp le_rfl (stamp_hit hz le_rfl hp)
  rw [selected_zero] at hx
  rw [posAt,level_last,(stamp_hit hz le_rfl hp).1.1,← hd]
  exact lt_of_not_ge fun he => hN n (by omega) x (mem_filter.mpr ⟨hx,he⟩)
    ⟨z,hd.symm ▸ hx',rfl⟩

lemma no_spikes_confined (hz : z ∈ remains 0) (h : address z ∉ spikesOften) :
    ∀ᶠ m in atTop, confined m (takeBits (lengthAt m) z) := by
  obtain ⟨N,hN⟩ := no_spikes hz h
  have hd : ∀ᶠ j : ℕ in atTop, 2 ≤ width*j :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop width_pos).eventually (eventually_ge_atTop _)
  filter_upwards [hd,eventually_ge_atTop N,eventually_gt_atTop 0] with m hw hn hm
  have ht : N ≤ m^3 := hn.trans (by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 3))
  have hh (i : ℕ) (hl : m^3 ≤ i) (hu : i ≤ 4*m^3) :
      |posAt z (stamp z i)| ≤ width/8*(3*(m:ℝ)) := by
    have hd := (stamp_range hz le_rfl (lt_of_lt_of_le (by positivity) hl)).2
    exact (hN i (ht.trans hl)).le.trans (mul_le_mul_of_nonneg_left
      (third_le (by omega : stamp z i+1 ≤ 12*m^3)) (by have := width_pos; positivity))
  intro j hj hj'
  rw [pos_on _ hj']
  obtain ⟨i,hi,hu,ha,hb⟩ := bracket hz hm hj hj'
  have he := between hz (lt_of_lt_of_le (by positivity) hi) ha hb
  rw [abs_le]
  have h₁ := abs_le.mp (hh i hi (by omega))
  have h₂ := abs_le.mp (hh (i+1) (by omega) hu)
  constructor <;> linarith

lemma tree_cover : tree ⊆ spikesOften ∪ confinedOften := by
  rintro _ ⟨z,hz,rfl⟩
  by_cases h : address z ∈ spikesOften
  · exact Or.inl h
  right
  intro N
  obtain ⟨m,hm,hc⟩ := ((eventually_ge_atTop N).and (no_spikes_confined hz h)).exists
  exact ⟨m,hm,_,mem_filter.mpr ⟨mem_univ _,hc⟩,z,rfl,rfl⟩

theorem small_gauge (cert : Grid.Certificate) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a → a ≤ A → Measure.mkMetric (little a) tree = 0 := by
  obtain ⟨A,hA,hs⟩ := spike_null cert
  refine ⟨min A (1/16),by positivity,fun a ha hb => ?_⟩
  apply measure_mono_null tree_cover
  exact measure_union_null (hs a (hb.trans (min_le_left _ _)))
    (confined_null ha.le (hb.trans (min_le_right _ _)))

end
end Collatz.Weights
