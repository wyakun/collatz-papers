module

public import Weights.LongWord
public import Weights.Interfaces
public import Weights.Exact

/-! Optimal integer scales in every row and uniqueness at 4q+1. -/

@[expose] public section

namespace Collatz.Weights
namespace Slow

open Histories B2 Function Finset Clock
open scoped Classical

noncomputable section

variable {x y s n t k m a b q d r i : ℕ}

open Squares.Distances

variable {w v : ℝ}

lemma Ready.optimal (h : Ready r n x) (hx : x%2=1) (hr : r ≤ 3)
    (he : n = 4*q+1+r) (hd : dur n x = Clock.limit n) :
    Win n x ∧ toll n ≤ Histories.margin n x := by
  have hv := h.price
  have hy := odd_iter hx n
  have hu := price_top hy hr h.align
  have hg : Histories.gain n x = slowGain n := by rw [Histories.gain,hd,slowGain]
  rw [hg] at hv
  have hb : bias n x = table n (U^[n] x) :=
    le_antisymm ((Histories.actual hx n).le_table le_rfl) (by linarith only [hu,hv])
  have ht := price_previous hy hr h.align he
  have hj : toll n*slowGain n ≤ jump n (U^[n] x) := by
    rw [jump,← hb]
    linarith only [hv,ht]
  have hw : Win n x := by
    refine ⟨hx,hb,?_⟩
    rw [hb,← sub_pos]
    exact (mul_pos (toll_pos _) (slowGain_pos _)).trans_le hj
  refine ⟨hw,?_⟩
  rw [Histories.margin,ite_eq_left hw,hg,le_div_iff₀ (slowGain_pos _)]
  exact hj

lemma long_time (hr : r ≤ 3) (he : itinerary (4*q+1+r) x = longWord q r) :
    dur (4*q+1+r) x = Clock.limit (4*q+1+r) := by
  rw [dur,he,(long_shape q r).2.1,duration_phase hr]

lemma long_label (q : ℕ) (hr : r ≤ 3) :
    ∃ x ∈ labels (4*q+1+r), itinerary (4*q+1+r) x = longWord q r ∧
      dur (4*q+1+r) x = Clock.limit (4*q+1+r) := by
  obtain ⟨hl,_,hp⟩ := long_shape q r
  obtain ⟨x,hx,ho,hw⟩ := least_start hp
  rw [hl] at hw
  have hd := long_time hr hw
  have hv := ((ready_word ho hr hw).optimal ho hr rfl hd).1
  refine ⟨x,displayed_iff.mpr ⟨hv,?_⟩,hw,hd⟩
  rwa [dur,hw]

lemma gain_four (hn : 0 < n) : 512*slowGain (n+4) = 81*slowGain n := by
  have hl : Clock.limit (n+4) = Clock.limit n+9 := by unfold Clock.limit; omega
  rw [slowGain,slowGain,hl,pow_add,pow_add]
  ring

lemma alignedAt.same (h : alignedAt r n x) (g : alignedAt r n y) : table n x = table n y := by
  have hc : Nat.Coprime (3^n) 431 := (by decide : Nat.Coprime 3 431).pow_left _
  have hd : Nat.Coprime (3^n) (2^shiftBy r) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have hu := Nat.ModEq.cancel_left_of_coprime hc
    (show 431*(2^shiftBy r*x) ≡ 431*(2^shiftBy r*y) [MOD 3^n] from Nat.ModEq.trans h (Nat.ModEq.symm g))
  exact table_period (Nat.ModEq.cancel_left_of_coprime hd hu)

lemma top_hit (hr : r ≤ 3) (he : n = 4*q+1+r) (ha : alignedAt r n y) :
    431*table n y + 15*slowGain n = topValue r := by
  subst n
  obtain ⟨x,hx,hw,hd⟩ := long_label q hr
  have hv := (mem_labels.mp hx).1
  have hg := ready_word hv.1 hr hw
  rw [ha.same hg.align,← hv.2.1]
  have h := hg.price
  rw [Histories.gain,hd] at h
  exact h

theorem ready_exact (h : Ready r n x) (hx : x%2=1) (hr : r ≤ 3)
    (he : n = 4*q+1+r) (hd : dur n x = Clock.limit n) :
    Win n x ∧ Histories.margin n x = toll n := by
  obtain ⟨hw,hm⟩ := h.optimal hx hr he hd
  refine ⟨hw,le_antisymm ?_ hm⟩
  by_cases hn : n < 5
  · rw [toll,ite_eq_left hn]
    exact (margin_bounds hw).2
  obtain _|q := q
  · omega
  have ha : n-4 = 4*q+1+r := by omega
  have hu := top_hit hr ha (h.align.mono (Nat.sub_le n 4))
  have hv := top_hit hr he h.align
  have hh := table_mono (odd_iter hx n) (show n-4 ≤ n-1 by omega)
  have hg : Histories.gain n x = slowGain n := by rw [Histories.gain,hd,slowGain]
  have hs := gain_four (show 0 < n-4 by omega)
  rw [Nat.sub_add_cancel (by omega : 4 ≤ n)] at hs
  rw [Histories.margin,ite_eq_left hw,hg,div_le_iff₀ (slowGain_pos _),toll,ite_eq_right hn,jump]
  linarith only [hu,hv,hh,hs]

theorem sharp_word (hr : r ≤ 3) (hx : x%2=1)
    (he : itinerary (4*q+1+r) x = longWord q r) :
    Win (4*q+1+r) x ∧ Histories.margin (4*q+1+r) x = toll (4*q+1+r) :=
  ready_exact (ready_word hx hr he) hx hr rfl (long_time hr he)

theorem maximal_time (hn : 0 < n) :
    ∃ x ∈ labels n, dur n x = Clock.limit n ∧ Histories.margin n x = toll n := by
  let q := (n-1)/4
  let r := (n-1)%4
  have hr : r ≤ 3 := by unfold r; omega
  obtain ⟨x,hx,he,hd⟩ := long_label q hr
  rw [show n = 4*q+1+r by unfold q r; omega]
  exact ⟨x,hx,hd,(sharp_word hr (mem_labels.mp hx).1.1 he).2⟩

theorem only_one (q : ℕ) :
    ∃! x, x ∈ labels (4*q+1) ∧ dur (4*q+1) x = 9*q+2 := by
  obtain ⟨x,hx,hd,_⟩ := maximal_time (by omega : 0 < 4*q+1)
  rw [show Clock.limit (4*q+1)=9*q+2 by unfold Clock.limit; omega] at hd
  refine ⟨x,⟨hx,hd⟩,?_⟩
  rintro y ⟨hy,he⟩
  have hw := (mem_labels.mp hx).1
  have hv := (mem_labels.mp hy).1
  have hh := (unique_extreme hv he).trans (unique_extreme hw hd).symm
  exact unique_record_class hy hx (same_word hv.1 hw.1 hh).2.2

lemma odd_value (hw : Win n x) :
    ∃ u : ℕ, u%2=1 ∧ (2:ℝ)^dur n x * table n (U^[n] x) = u := by
  let l := itinerary n x
  have hh : Realizes l x := ⟨hw.1,by simp [l]⟩
  have hl : l.length = n := itinerary_length _ _
  have he := bias_word hh
  rw [hl,hw.2.1] at he
  refine ⟨Histories.offset l,?_,?_⟩
  · have hp : Positive l := positive_actual hw.1 n
    have hn := hw.depth
    cases h : l with
    | nil => rw [h] at hl; simp at hl; omega
    | cons a w =>
      rw [h] at hp
      exact offset_odd (hp a (by simp)) w
  rw [he,show dur n x=l.sum by rfl]
  field_simp

theorem scale_iff (n m : ℕ) :
    (∀ y : ℕ, ∃ v : ℕ, (2:ℝ)^m * table n y = v) ↔ Clock.limit n ≤ m := by
  constructor
  · intro h
    by_cases hn : 0 < n
    · obtain ⟨x,hx,ht,_⟩ := maximal_time hn
      obtain ⟨u,hu,he⟩ := odd_value (mem_labels.mp hx).1
      obtain ⟨v,hv⟩ := h (U^[n] x)
      by_contra! hh
      have h₀ : (2:ℝ)^(dur n x-m) * v = u := by
        rw [← hv,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega),he]
      have hd : 2^(dur n x-m)*v = u := by exact_mod_cast h₀
      have hd' : 2 ∣ u := hd ▸ dvd_mul_of_dvd_left
        (show 2 ∣ 2^(dur n x-m) from dvd_pow_self _ (by omega)) v
      omega
    unfold Clock.limit
    omega
  · intro h y
    exact Grid.table_nat_sharp (by unfold Clock.limit at h; omega) y

theorem scale_odd (n m:ℕ) :
    (∀ y : ℕ, y%2=1 → ∃ v:ℤ, (2:ℝ)^m * table n y = v) ↔ Clock.limit n ≤ m := by
  constructor
  · intro h
    have g (y:ℕ) (hy:y%2=1) : ∃v:ℕ, (2:ℝ)^m * table n y = v := by
      obtain ⟨v,hv⟩ := h y hy
      have ht : 0 ≤ (v:ℝ) := by rw [← hv]; exact mul_nonneg (by positivity) (table_nn _ _)
      have hu : 0≤ v := by exact_mod_cast ht
      exact ⟨v.toNat, by rw [hv, ← Int.cast_natCast, Int.toNat_of_nonneg hu]⟩
    apply (Slow.scale_iff n m).mp
    intro y
    by_cases hy : y%2=1
    · exact g _ hy
    have ho : (y+3^n)%2=1 := by
      rw [Nat.add_mod,Nat.pow_mod]
      norm_num
      omega
    rw [table_period (show y ≡ y+3^n [MOD 3^n] from (Nat.add_mod_right y _).symm)]
    exact g _ ho
  · intro hm y _
    obtain ⟨v,hv⟩ := (Slow.scale_iff n m).mpr hm y
    exact ⟨v, by simpa using hv⟩

end
end Slow
end Collatz.Weights
