module

public import Collatz.Precision.JointWindow
public import Collatz.IntegerWindow.Cuts

/-!
# Integer representatives of a word in a translated interval

Dates start at zero. The last state is an output, so its parity is free.
-/

@[expose] public section

namespace Collatz.IntegerWindow

open Finset Rees Matching Function Precision JointWindow Classical

noncomputable section

def dates (S x : ℕ) := (range S).filter fun j => T^[j] x % 2 = 1

def lift (s S j : ℕ) (W : Word) := (schedule S W).n s + N S * j

def starts (s S h p a b : ℕ) (X L : ℝ) : Finset ℕ :=
  (range (⌊X+L⌋₊+1)).filter fun x =>
    X ≤ x ∧ (x:ℝ) < X+L ∧ x%2 = 1 ∧ oddCount x S = s ∧
    x ≡ a [MOD M h] ∧ T^[S] x ≡ b [MOD N p]

def localTest (s S h p a b : ℕ) (X L : ℝ) (j : ℕ) :=
  test s h p (back a (N S*j) (M h)) (back b (M s*j) (N p)) .left
    (segment (X/N S) ((X+L)/N S) j)

def choices (s S h p a b : ℕ) (X L : ℝ) (j : ℕ) :=
  (words s S).filter fun W => localTest s S h p a b X L j (schedule S W)

variable {s S j h p a b x : ℕ} {W : Word} {X L : ℝ}

lemma dates_card (S x : ℕ) : (dates S x).card = oddCount x S := by
  induction S with
  | zero => simp [dates]
  | succ S ih =>
    have hn : S ∉ dates S x := by simp [dates]
    unfold dates at *
    rw [range_add_one,filter_insert,oddCount]
    by_cases ho : T^[S] x % 2 = 1
    · rw [ite_eq_left ho,card_insert_of_notMem hn,ih,ho]
    rw [ite_eq_right ho,ih]
    omega

lemma dates_iff (hw : W ∈ words s S) :
    (schedule S W).Follows s x ↔ dates S x = W := by
  constructor
  · intro hd
    ext i
    simp only [dates,mem_filter,mem_range]
    by_cases hi : i < S
    · exact (and_iff_right hi).trans
        ((hd.at_time (by rwa [terminal hw])).trans (occurs hw).symm)
    simp [hi,show i ∉ W from fun h => hi (mem_range.mp ((good.mp hw).1 h))]
  intro hd
  unfold Schedule.Follows
  funext i
  apply decide_eq_decide.mpr
  change T^[i.val] x % 2 = 1 ↔ ∃ t : Fin s, (schedule S W).E t.val = i.val
  have hi : i.val < S := i.isLt.trans_eq (terminal hw)
  have he : (T^[i.val] x % 2 = 1) ↔ i.val ∈ W := by
    have hq : i.val ∈ dates S x ↔ i.val ∈ W := iff_of_eq
      (congrArg (fun V => i.val ∈ V) hd)
    simpa [dates,hi] using hq
  rw [he,occurs hw]
  exact ⟨fun ⟨t,ht,e⟩ => ⟨⟨t,ht⟩,e⟩,fun ⟨t,e⟩ => ⟨t,t.isLt,e⟩⟩

theorem identify (hw : W ∈ words s S) :
    dates S x = W ↔ ∃ j, x = lift s S j W := by
  rw [← dates_iff hw,((schedule S W).n_follows s).lifts ((schedule S W).n_lt s),
    terminal hw]
  rfl

theorem lift_data (hw : W ∈ words s S) (j : ℕ) :
    dates S (lift s S j W) = W ∧ lift s S j W / N S = j ∧
    T^[S] (lift s S j W) = (schedule S W).u s + M s * j := by
  have hd := ((schedule S W).n_follows s).lift j
  rw [Schedule.canonical_end,terminal hw] at hd
  have hn := (schedule S W).n_lt s
  rw [terminal hw] at hn
  refine ⟨(dates_iff hw).mp hd.1,?_,hd.2⟩
  rw [lift,Nat.add_mul_div_left _ _ (N_pos _),Nat.div_eq_of_lt hn,zero_add]

lemma mem_starts :
    x ∈ starts s S h p a b X L ↔ X ≤ x ∧ (x:ℝ) < X+L ∧ x%2 = 1 ∧
      oddCount x S = s ∧ x ≡ a [MOD M h] ∧ T^[S] x ≡ b [MOD N p] := by
  rw [starts,mem_filter,mem_range,and_iff_right_of_imp]
  intro hx
  exact Nat.lt_succ_of_le (Nat.le_floor hx.2.1.le)

lemma available_word (hS : 0 < S) (hx : x ∈ starts s S h p a b X L) :
    dates S x ∈ words s S := by
  obtain ⟨_,_,ho,hc,_⟩ := mem_starts.mp hx
  exact good.mpr ⟨filter_subset _ _,(dates_card _ _).trans hc,by simp [dates,hS,ho]⟩

lemma lifted_ratio (hw : W ∈ words s S) (j : ℕ) :
    (lift s S j W:ℝ)/N S = Side.left.coordinate (schedule S W) s + j := by
  rw [lift,Side.coordinate,terminal hw,Nat.cast_add,Nat.cast_mul,add_div,
    mul_div_cancel_left₀ _ (N_real S).ne']

lemma lifted_interval (hw : W ∈ words s S) :
    (X ≤ lift s S j W ∧ (lift s S j W:ℝ) < X+L) ↔
      X/N S ≤ Side.left.coordinate (schedule S W) s + j ∧
      Side.left.coordinate (schedule S W) s + j < (X+L)/N S := by
  rw [← lifted_ratio hw,div_le_div_iff_of_pos_right (N_real _),
    div_lt_div_iff_of_pos_right (N_real _)]

theorem choice_iff (hs : 0 < s) (hw : W ∈ words s S) :
    lift s S j W ∈ starts s S h p a b X L ↔
      localTest s S h p a b X L j (schedule S W) := by
  obtain ⟨hw',_,ht⟩ := lift_data hw j
  obtain ⟨hr,hr'⟩ := Side.left.within (schedule S W) s
  have ho := ((dates_iff hw).mpr hw').starts_odd (first hw) hs
  have hc : oddCount (lift s S j W) S = s := by
    rw [← dates_card,hw',(good.mp hw).2.1]
  rw [mem_starts,ht,localTest,test,segment_iff hr hr',← lifted_interval hw,
    Schedule.event,← back_iff (M_pos _),← back_iff (N_pos _)]
  change _ ↔ (lift s S j W ≡ a [MOD M h] ∧ _) ∧ _
  tauto

theorem count (hs : 0 < s) (ht : s ≤ S) (h p a b : ℕ) (X L : ℝ) :
    (starts s S h p a b X L).card =
      ∑ j ∈ tiles (X/N S) ((X+L)/N S), (choices s S h p a b X L j).card := by
  symm
  rw [← card_sigma]
  refine card_bij (fun z _ => lift s S z.1 z.2) ?_ ?_ ?_
  · rintro ⟨j,W⟩ hz
    obtain ⟨_,hw⟩ := mem_sigma.mp hz
    obtain ⟨hw,hc⟩ := mem_filter.mp hw
    exact (choice_iff hs hw).mpr hc
  · rintro ⟨j,W⟩ hj ⟨i,V⟩ hi he
    have hw := (mem_filter.mp (mem_sigma.mp hj).2).1
    have hv := (mem_filter.mp (mem_sigma.mp hi).2).1
    change lift s S j W = lift s S i V at he
    obtain ⟨h₁,h₂,_⟩ := lift_data hw j
    obtain ⟨h₃,h₄,_⟩ := lift_data hv i
    have e : j = i := h₂.symm.trans ((congrArg (fun t => t/N S) he).trans h₄)
    have e' : W = V := h₁.symm.trans ((congrArg (dates S) he).trans h₃)
    rw [e,e']
  intro x hx
  have hw := available_word (hs.trans_le ht) hx
  obtain ⟨j,he⟩ := (identify hw).mp rfl
  let W := dates S x
  have ha := mem_starts.mp hx
  have hb := (lifted_interval (j := j) (X := X) (L := L) hw).mp
    (show X ≤ lift s S j W ∧ (lift s S j W:ℝ) < X+L from
      he ▸ (show X ≤ x ∧ (x:ℝ) < X+L from ⟨ha.1,ha.2.1⟩))
  obtain ⟨hr,hr'⟩ := Side.left.within (schedule S W) s
  refine ⟨⟨j,W⟩,mem_sigma.mpr ⟨mem_tiles hb.1 hb.2 hr hr',
    mem_filter.mpr ⟨hw,(choice_iff hs hw).mp ?_⟩⟩,he.symm⟩
  exact he ▸ hx

end

end Collatz.IntegerWindow
