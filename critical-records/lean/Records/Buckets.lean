module

public import Records.LastCut

/-! A bijection for a translated interval with any word selection implying the record test. The bijection also applies to the intercept tail. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open IntegerWindow Matching
variable {n S p b j : ℕ} {A : Request} {t : ℝ} {w : Bits S}

def bucket (A : Request) (n S p b : ℕ) (P : Bits S → Prop) :=
  (starts n S A.h p A.a b A.Z A.Y).filter fun X => P (bits X S) ∧ digits A.ds X

def selected (A : Request) (n S p b j : ℕ) (P : Bits S → Prop) :=
  (univ : Finset (Bits S)).filter fun w => P w ∧ tests half (A.cuts n S p b j) n w

lemma mem_selected {P : Bits S → Prop} :
    w ∈ selected A n S p b j P ↔ P w ∧ tests half (A.cuts n S p b j) n w :=
  by simp [selected]

lemma cuts_iff (hn : 0 < n) (hw : marks w ∈ words n S)
    (hf : ∀ i ∈ A.ds, i.b ≤ S) (p b j : ℕ) :
    tests half (A.cuts n S p b j) n w ↔
      lift n S j (marks w) ∈ starts n S A.h p A.a b A.Z A.Y ∧ digits A.ds (lift n S j (marks w)) := by
  have he := reading hw j
  have hc : oddCount (lift n S j (marks w)) S = n := by
    rw [← dates_card,(lift_data hw j).1,(good.mp hw).2.1]
  have hd := digits_test A.ds hn hc hf
  rw [he] at hd
  rw [Request.cuts,tests,List.forall_mem_cons,last_iff A _ _ _ _ _ hn hw,← hd]
  rfl

theorem count_bucket (hn : 0 < n) (hf : ∀ i ∈ A.ds, i.b ≤ S)
    (p b : ℕ) (P : Bits S → Prop) (hP : ∀ w, P w → actual n t w) :
    (bucket A n S p b P).card = ∑ j ∈ A.parts S, (selected A n S p b j P).card := by
  symm
  rw [← card_sigma]
  refine card_bij (fun z _ => lift n S z.1 (marks z.2)) ?_ ?_ ?_
  · rintro ⟨j,w⟩ hz
    obtain ⟨hp,ht⟩ := mem_selected.mp (mem_sigma.mp hz).2
    have hw := legal_word (hP _ hp) hn
    obtain ⟨ha,hd⟩ := (cuts_iff hn hw hf p b j).mp ht
    exact mem_filter.mpr ⟨ha,by rw [reading hw]; exact hp,hd⟩
  · rintro ⟨j,w⟩ hj ⟨i,v⟩ hi he
    have hw := legal_word (hP _ (mem_selected.mp (mem_sigma.mp hj).2).1) hn
    have hv := legal_word (hP _ (mem_selected.mp (mem_sigma.mp hi).2).1) hn
    change lift n S j (marks w) = lift n S i (marks v) at he
    have h₁ := ((lift_data hw j).2.1.symm.trans
      (congrArg (fun z => z/N S) he)).trans (lift_data hv i).2.1
    have h₂ := ((reading hw j).symm.trans (congrArg (fun z => bits z S) he)).trans (reading hv i)
    change w = v at h₂
    rw [h₁,h₂]
  intro X hx
  obtain ⟨ha,hp,hd⟩ := mem_filter.mp hx
  have hw := legal_word (hP _ hp) hn
  obtain ⟨j,he⟩ := (identify hw).mp (marks_bits X S).symm
  have hh := mem_starts.mp ha
  have hb := (lifted_interval (j := j) (X := A.Z) (L := A.Y) hw).mp
    (show A.Z ≤ lift n S j (marks (bits X S)) ∧
      (lift n S j (marks (bits X S)):ℝ) < A.Z+A.Y from
      he ▸ (show A.Z ≤ X ∧ (X:ℝ) < A.Z+A.Y from ⟨hh.1,hh.2.1⟩))
  obtain ⟨hr,hr'⟩ := Side.left.within (schedule S (marks (bits X S))) n
  refine ⟨⟨j,bits X S⟩,mem_sigma.mpr ⟨mem_tiles hb.1 hb.2 hr hr',
    mem_selected.mpr ⟨hp,(cuts_iff hn hw hf p b j).mpr ?_⟩⟩,he.symm⟩
  rw [← he]
  exact ⟨ha,hd⟩

lemma sum_bucket (hn : 0 < n) (hf : ∀ i ∈ A.ds, i.b ≤ S)
    (p b : ℕ) (P : Bits S → Prop) (hP : ∀ w, P w → actual n t w) :
    ((bucket A n S p b P).card:ℝ) =
    ∑ j ∈ A.parts S, ((selected A n S p b j P).card:ℝ) := by
  rw [count_bucket hn hf p b P hP,Nat.cast_sum]

end Starts

end
end Collatz.B2
