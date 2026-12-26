module

public import Records.RecordFlow
public import Records.Thin

/-! The early record test and the terminal lower bound for an arbitrary realization of an actual word. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real Function
variable {m p S n X Y : ℕ} {w z : Bits S} {t g b : ℝ}

lemma Wins.shorter (h : Wins Y n g b t) (hp : Path X Y n g b) (hm : m ≤ n) :
    ∃ Z f c, Path X Z m f c ∧ Wins Z m f c t := by
  induction hp with
  | nil =>
    have : m = 0 := by omega
    subst m
    exact ⟨_,_,_,.nil _ (by assumption),h⟩
  | @snoc z y k a g b hp hy ha e ih =>
    by_cases he : m = k+1
    · subst m
      exact ⟨y,_,_,hp.snoc hy ha e,h⟩
    have q : Path z y 1 (scale a) (1/(2:ℝ)^a) := by
      simpa [up] using (Path.nil z hp.end_odd).snoc hy ha e
    apply ih _ (by omega)
    apply Wins.prefix q
    rw [show b*scale a+1/2^a = up a b by unfold scale up; ring]
    exact h

lemma front_nested {i : ℕ} (hi : i ≤ p) (hp : p ≤ S) (w : Bits S) :
    front i (front p w) = front i w := by
  funext j
  have := j.isLt
  rw [front,dite_eq_left (by omega),front,dite_eq_left (by simp; omega),
    front,dite_eq_left (by omega)]

lemma front_bits {i : ℕ} (hi : i ≤ S) (X : ℕ) :
    front i (bits X S) = bits X i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [append_bits,front_append]

lemma input_front (hp : p ≤ S) (w : Bits S) (i : ℕ) (hi : i < p) :
    input (front p w) i = input w i := by
  rw [input,dite_eq_left hi,front,dite_eq_left (by simp; omega),input,dite_eq_left (by omega)]

lemma early_record (h : actual n t w) (hp : p ≤ S) (hm : 0 < m) (hn : m ≤ n)
    (hc : m+1 ≤ ones w p) (hz : front p w = front p z) :
    ∃ i ≤ S, actual m t (front i z) ∧ (i = S ∨ input z i = 1) := by
  obtain ⟨hw,X,⟨rfl,hX⟩,hr⟩ := h
  rw [hw] at hX
  have hv : Wins (T^[S] X) n (gain (bits X S)) (flow 0 (bits X S) S) t := by
    cases n with
    | zero => omega
    | succ n => exact (record_iff hX).mp hr
  obtain ⟨Z,f,c,hp',hv'⟩ := hv.shorter hX hn
  obtain ⟨i,hi,hk,hf,he⟩ := hp'.encode
  have ht : i < p := by
    rw [ones_bits X hp] at hc
    have hs := count_bits X i
    by_contra! hle
    have := odd_mono X hle
    omega
  have h₁ := ht.le.trans hp
  refine ⟨i,h₁,?_,.inr ?_⟩
  · rw [← front_nested ht.le hp,← hz,front_nested ht.le hp,front_bits h₁]
    have hg : gain (bits X i) = f := by rw [gain,hk,hf]
    have hb : flow 0 (bits X i) i = c := by rw [flow_num,he]
    refine ⟨hk,X,⟨rfl,?_⟩,?_⟩ <;> rw [hi,hg,hb]
    · rw [hk]; exact hp'
    cases m with
    | zero => omega
    | succ m => exact (record_iff hp').mpr hv'
  rw [← input_front hp z i ht,← hz,input_front hp _ i ht,
    input,dite_eq_left (ht.trans_le hp)]
  simp [bits,hi,hp'.end_odd]

lemma table_lower (h : reads w X) (hc : count w = n)
    (hr : Record n (T^[S] X) (gain w) (flow 0 w S) t) (hm : m < n) :
    table m (T^[S] X) + t*gain w ≤ flow 0 w S := by
  obtain ⟨z,k,g,hk,hp⟩ := table_attains h.2.end_odd m
  have hn : 0 < n := by omega
  have h₁ := h.2
  rw [hc] at h₁
  cases n with
  | zero => omega
  | succ n =>
    have hv := (record_iff h₁).mp hr
    by_contra! hgt
    exact hv hp (Or.inl ⟨by omega,Or.inr (by linarith)⟩)

end
end Collatz.B2
