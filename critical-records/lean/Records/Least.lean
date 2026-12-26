module

public import Records.Margin

/-! Bijection between the selected words and their least positive representatives. The stopping bit is part of the residue. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

def blank (a y : ℝ) : Request := ⟨a,y,0,0,[]⟩
def allStarts (n S : ℕ) (t : ℝ) := frame (blank 0 (N (S+1))) n S t
def base (n S : ℕ) := allStarts n S 0

lemma blank_iff {a y : ℝ} :
    (blank a y).accepts X ↔ a ≤ X ∧ (X:ℝ) < a+y := by
  simp [blank,Request.accepts,digits,Nat.ModEq,M,Nat.mod_one]

lemma blank_valid {a y : ℝ} (ha : 0 ≤ a) (hy : 0 < y) :
    (blank a y).Valid α D n :=
  ⟨ha,hy,by simp [blank],by simp [blank],by simp [blank]⟩

lemma blank_price (a y : ℝ) (p : ℕ) : (blank a y).price p = N p := by
  simp [blank,Request.price,K,M,Starts.width,N]

lemma blank_need (a y : ℝ) (n p : ℕ) : (blank a y).need n p =
    p + max 0 (log 3/log 2*n-log y/log 2) := by
  simp [blank,Request.need,Starts.width]

lemma all_iff (hn : 0 < n) :
    X ∈ allStarts n S t ↔ X < N (S+1) ∧ retained n t X ∧ time n X=S := by
  rw [allStarts,mem_frame hn,blank_iff]
  rw [zero_add,and_iff_right (Nat.cast_nonneg X),Nat.cast_lt]

lemma base_iff (hn : 0 < n) :
    X ∈ base n S ↔ X < N (S+1) ∧ retained n 0 X ∧ time n X=S := all_iff hn

lemma margin_filter (hn : 0 < n) (ht : 0 ≤ t) (S : ℕ) :
    (base n S).filter (fun X => t ≤ margin n X) = allStarts n S t := by
  ext X
  rw [mem_filter,base_iff hn,all_iff hn]
  exact ⟨fun ⟨⟨hl,hr,hs⟩,he⟩ => ⟨hl,(threshold hr).mp he,hs⟩,
    fun ⟨hl,hr,hs⟩ => ⟨⟨hl,retained_mono hr ht,hs⟩,(threshold (retained_mono hr ht)).mpr hr⟩⟩

lemma final_bit (ho : T^[S] X%2=1) :
    bits X (S+1) = Fin.append (bits X S) (fun _ : Fin 1 => true) := by
  rw [append_bits]
  congr 1
  funext i
  fin_cases i
  simp [bits,ho]

lemma read_final {w : Bits S}
    (h : bits X (S+1) = Fin.append w (fun _ : Fin 1 => true)) :
    bits X S = w ∧ T^[S] X%2=1 := by
  constructor
  · rw [← front_bits (Nat.le_succ S),h,front_append]
  have he := congrFun h (Fin.natAdd S (0 : Fin 1))
  rw [Fin.append_right] at he
  exact of_decide_eq_true he

lemma actual_bits (hn : 0 < n) (h : X ∈ allStarts n S t) :
    actual n t (bits X S) ∧ T^[S] X%2=1 := by
  obtain ⟨_,hr,rfl⟩ := (all_iff hn).mp h
  exact ⟨(actual_at hn hr.1).mpr hr,odd_at hr.1 n⟩

lemma first_rep (hn : 0 < n) (h : X ∈ allStarts n S t)
    (he : bits X S = bits Y S) (hy : T^[S] Y%2=1) : Y%N (S+1) = X := by
  have h₁ := final_bit (actual_bits hn h).2
  rw [he,← final_bit hy] at h₁
  have hd : Y%N (S+1) = X%N (S+1) := (bits_iff _ _ _).mp h₁.symm
  rw [hd,Nat.mod_eq_of_lt ((all_iff hn).mp h).1]

theorem least_count (hn : 0 < n) (S : ℕ) (t : ℝ) :
    ((allStarts n S t).card:ℝ) = Band.number n S t := by
  unfold Band.number multiplicity
  apply congrArg Nat.cast
  refine card_bij (fun X _ => bits X S) ?_ ?_ ?_
  · intro X hx
    exact mem_filter.mpr ⟨mem_univ _,(actual_bits hn hx).1⟩
  · intro X hx Y hy he
    have hh := first_rep hn hx he (actual_bits hn hy).2
    rwa [Nat.mod_eq_of_lt ((all_iff hn).mp hy).1,eq_comm] at hh
  intro w hw
  obtain ⟨x,hx⟩ := (parity_bijective (S+1)).surjective
    (Fin.append w (fun _ : Fin 1 => true))
  obtain ⟨he,ho⟩ := read_final (X := x.val) hx
  have ha := (mem_filter.mp hw).2
  have hr := retained_at hn (show actual n t (bits x.val S) by rwa [he]) ho
  exact ⟨x.val,(all_iff hn).mpr ⟨x.isLt,hr⟩,he⟩

end Energy

end
end Collatz.B2
