module

public import Collatz.Rates.Words

/-!
# Splitting and reversing a finite word

The product formula is used twice to isolate two edge tests and a point
probability in the middle block.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {m n i : ℕ}

lemma ones_append_left (u : Bits m) (v : Bits n) (hi : i ≤ m) :
    ones (Fin.append u v) i = ones u i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ones_succ _ (by omega : i < m+n),ih (by omega),ones_succ u hi]
    rw [show (⟨i,by omega⟩ : Fin (m+n)) = Fin.castAdd n (⟨i,hi⟩ : Fin m) from rfl,
      Fin.append_left]

lemma ones_append_right (u : Bits m) (v : Bits n) (hi : i ≤ n) :
    ones (Fin.append u v) (m+i) = count u + ones v i := by
  induction i with
  | zero => simp [ones_append_left u v le_rfl,count]
  | succ i ih =>
    rw [← Nat.add_assoc,ones_succ _ (by omega : m+i < m+n),ih (by omega),ones_succ v hi]
    rw [show (⟨m+i,by omega⟩ : Fin (m+n)) = Fin.natAdd m (⟨i,hi⟩ : Fin n) from rfl,
      Fin.append_right,Nat.add_assoc]

lemma count_append (u : Bits m) (v : Bits n) :
    count (Fin.append u v) = count u + count v := ones_append_right u v le_rfl

lemma wt_append (q : ℝ) (u : Bits m) (v : Bits n) :
    wt q (Fin.append u v) = wt q u * wt q v := by
  have hu := count_le u
  have hv := count_le v
  unfold wt
  rw [count_append,show m+n-(count u+count v) = (m-count u)+(n-count v) by omega,
    pow_add,pow_add]
  ring

lemma E_append (m n : ℕ) (q : ℝ) (f : Bits (m+n) → ℝ) :
    E q f = E q (fun u : Bits m => E q (fun v : Bits n => f (Fin.append u v))) := by
  unfold E
  rw [← Equiv.sum_comp (Fin.appendEquiv m n) (fun w => wt q w * f w), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  change wt q (Fin.append u v) * f (Fin.append u v) = _
  rw [wt_append,mul_assoc]

lemma E_swap {q : ℝ} (f : Bits m → Bits n → ℝ) :
    E q (fun u => E q (f u)) = E q (fun v => E q (fun u => f u v)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def revBits (w : Bits n) : Bits n := fun i => w i.rev

lemma rev_rev (w : Bits n) : revBits (revBits w) = w := by
  funext j
  simp [revBits]

lemma ones_rev (w : Bits n) (hi : i ≤ n) :
    ones (revBits w) i + ones w (n-i) = count w := by
  induction i with
  | zero => simp [count]
  | succ i ih =>
    specialize ih (by omega)
    rw [ones_succ _ hi]
    rw [show n-i = n-(i+1)+1 by omega, ones_succ w (show n-(i+1) < n by omega)] at ih
    have he : (⟨i,hi⟩ : Fin n).rev = ⟨n-(i+1),by omega⟩ := Fin.ext (Fin.val_rev _)
    rw [revBits,he]
    omega

lemma count_rev (w : Bits n) : count (revBits w) = count w := by
  simpa [count] using ones_rev w le_rfl

lemma prob_rev (q : ℝ) (P : Bits n → Prop) :
    prob q (fun w => P (revBits w)) = prob q P :=
  prob_equiv q ⟨revBits,revBits,rev_rev,rev_rev⟩ count_rev P

/-- Integrate out the middle word subject to arbitrary tests on the edge words. -/
lemma three_blocks {a b c : ℕ} {q K : ℝ} (hq : Bias q) (hK : 0 ≤ K)
    {P : Bits (a+(b+c)) → Prop} {A : Bits a → Prop} {C : Bits c → Prop}
    (hl : ∀ u v w, P (Fin.append u (Fin.append v w)) → A u ∧ C w)
    (hm : ∀ u w, prob q (fun v : Bits b => P (Fin.append u (Fin.append v w))) ≤ K) :
    prob q P ≤ K * prob q A * prob q C := by
  unfold prob
  rw [E_append,show K * E q (fun u => if A u then (1:ℝ) else 0) *
    E q (fun w => if C w then (1:ℝ) else 0) =
    (K * E q (fun w => if C w then (1:ℝ) else 0)) *
    E q (fun u => if A u then (1:ℝ) else 0) by ring,← E_mul]
  apply E_mono hq
  intro u
  rw [E_append,E_swap (fun v : Bits b => fun w : Bits c =>
    if P (Fin.append u (Fin.append v w)) then (1:ℝ) else 0)]
  rw [← E_mul,mul_comm,← E_mul]
  apply E_mono hq
  intro w
  by_cases h : A u ∧ C w
  · simpa [h.1,h.2,prob] using hm u w
  have hn : ∀ v : Bits b, ¬P (Fin.append u (Fin.append v w)) := fun v hv => h (hl u v w hv)
  simp only [hn,ite_false,E_const]
  split <;> split <;> simp [hK]

end Collatz.Rates
