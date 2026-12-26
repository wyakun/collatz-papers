module

public import Records.FirstRecord
public import Records.Propagation

/-! Invariance of the normalized boundary sum and periodic table on words sharing the two reserves. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real Function Rees Exchange Exchange.FreeWord
variable {S p m n i X Y : ℕ} {x y : Bits S}

theorem reads_exists (hi : 0 < S) (hw : x ⟨0,hi⟩ = true) : ∃ X, reads x X := by
  let e : Bits 1 := fun _ => true
  obtain ⟨X,hX⟩ := realize (Fin.append x e)
  have hx : bits X S = x := by rw [← front_bits (Nat.le_add_right S 1),hX,front_append]
  have ht := congrFun (bits_end X hX) ⟨0,by decide⟩
  have ho : T^[S] X % 2 = 1 := by
    simp only [bits,e,iterate_zero_apply] at ht
    have hh := of_decide_eq_true ht
    exact hh
  have hs : X % 2 = 1 := by
    have hc := congrFun hx ⟨0,hi⟩
    rw [hw] at hc
    simp only [bits,iterate_zero_apply] at hc
    have hh := of_decide_eq_true hc
    exact hh
  let F := localWord S (pad x)
  have hf : F.E (count x) = S := local_end (pad_mem x)
  have hu (j : ℕ) (hj : j < S) : T^[j] X % 2 = 1 ↔ ∃ i < count x, F.E i = j := by
    rw [← local_bits (pad_mem x) j,pad_bit x ⟨j,hj⟩,← hx]
    simp [bits]
  have h : F.Follows (count x) X := by
    funext j
    apply decide_eq_decide.mpr
    rw [hu j.val (j.isLt.trans_eq hf)]
    exact ⟨fun ⟨i,hj,e'⟩ => ⟨⟨i,hj⟩,e'⟩,fun ⟨i,e'⟩ => ⟨i,i.isLt,e'⟩⟩
  obtain ⟨j,_,hj⟩ := (hu 0 hi).mp (by simpa using hs)
  have hz : F.E 0 = 0 := Nat.eq_zero_of_le_zero ((F.inc.monotone (Nat.zero_le j)).trans_eq hj)
  have hh := schedule_path h hz hs (by rw [hf]; exact ho) le_rfl
  rw [hf] at hh
  exact ⟨X,hx,by rw [flow_num]; exact hh⟩

lemma front_count (hp : p ≤ S) (x : Bits S) : count (front p x) = ones x p := by
  have he := (front_pair (h := 0) hp le_rfl x).1
  rw [level_last] at he
  simp only [level,Rates.height,one_mul] at he
  exact_mod_cast (by linarith : (count (front p x):ℝ) = ones x p)

lemma front_eq (hp : p ≤ S) (hf : front p x = front p y) (hi : i < p) :
    x ⟨i,hi.trans_le hp⟩ = y ⟨i,hi.trans_le hp⟩ := by
  have he := congrFun hf ⟨i,hi⟩
  simpa only [front,dite_eq_left (hi.trans_le hp)] using he

lemma shared_table (hp : p ≤ S) (he : ending p x = ending p y)
    (hm : m ≤ count (ending p x)) (hx : bits X S = x) (hy : bits Y S = y) :
    table m (T^[S] X) = table m (T^[S] Y) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm] at hk
  subst S
  obtain ⟨u,v,rfl⟩ := unpack x
  obtain ⟨w,z,rfl⟩ := unpack y
  simp only [ending_append] at he hm
  subst z
  exact suffix_table hm hx hy

lemma shared_last (hp : p ≤ S) (he : ending p x = ending p y) (hc : count x = count y)
    (hi : S-p ≤ i) (hi' : i < S) :
    ones x i = ones y i ∧ input x i = input y i := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm] at hk
  subst S
  obtain ⟨u,v,rfl⟩ := unpack x
  obtain ⟨w,z,rfl⟩ := unpack y
  simp only [ending_append] at he
  subst z
  simp only [count_append,Nat.add_right_cancel_iff] at hc
  rw [Nat.add_sub_cancel] at hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hj : j < p := by omega
  rw [ones_append_right u v hj.le,ones_append_right w v hj.le,hc]
  refine ⟨rfl,?_⟩
  rw [input,input,dite_eq_left hi',dite_eq_left hi',
    show (⟨k+j,hi'⟩ : Fin (k+p)) = Fin.natAdd k (⟨j,hj⟩ : Fin p) from rfl,
    Fin.append_right,Fin.append_right]

lemma ones_mono (x : Bits S) {j : ℕ} (h : i ≤ j) (hj : j ≤ S) : ones x i ≤ ones x j := by
  obtain ⟨X,rfl⟩ := realize x
  rw [ones_bits X hj,ones_bits X (h.trans hj)]
  exact odd_mono X h

lemma before_last (hp : p ≤ S) (x : Bits S) :
    ones x (S-p) + count (ending p x) = count x := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm] at hk
  subst S
  obtain ⟨u,v,rfl⟩ := unpack x
  rw [Nat.add_sub_cancel,ones_append_left _ _ le_rfl,ending_append,count_append]
  rfl

lemma interior_zero (h : reserves p m x) (hl : p ≤ i) (hr : i < S-p) :
    (if ones x i < m ∨ count x-m ≤ ones x i then term x S i else 0) = 0 := by
  by_cases ht : input x i = 0
  · simp [term,ht]
  have hi : i < S := by omega
  have he := (input_binary x hi).resolve_left ht
  have h₁ : m+1 ≤ ones x i := h.2.1.trans (ones_mono x hl hi.le)
  have h₂ := ones_mono x (show i+1 ≤ S-p by omega) (Nat.sub_le _ _)
  have h₃ : ones x (i+1) = ones x i + 1 := by
    have ha := input_step x hi
    rw [he] at ha
    exact_mod_cast ha
  have h₄ := before_last h.1 x
  have h₅ := h.2.2
  exact ite_eq_right (by omega)

lemma boundary_fixed (hr : reserves p m x) (hc : count x = count y)
    (hf : front p x = front p y) (he : ending p x = ending p y) :
    boundary m x = boundary m y := by
  have hp := hr.1
  have hy : reserves p m y := by
    refine ⟨hp,?_,by rw [← he]; exact hr.2.2⟩
    rw [← front_count hp,← hf,front_count hp]
    exact hr.2.1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  by_cases hm : p ≤ i ∧ i < S-p
  · rw [interior_zero hr hm.1 hm.2,interior_zero hy hm.1 hm.2]
  have hu : ones x i = ones y i ∧ input x i = input y i := by
    by_cases hk : i < p
    · rw [← front_count hi'.le,← front_count hi'.le,← front_nested hk.le hp,
        ← front_nested (w := y) hk.le hp,hf,← input_front hp x i hk,
        ← input_front hp y i hk,hf]
      exact ⟨rfl,rfl⟩
    exact shared_last hp he hc (by omega) hi'
  have hj : level x i = level y i := by simp [level,Rates.height,hu.1]
  simp only [term,level_last,hc,hj,hu.1,hu.2]

end
end Collatz.B2
