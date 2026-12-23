module

public import Collatz.Bridge.Line
public import Collatz.Rates.Barrier

/-!
# Bernoulli weights on lists and on finite binary functions
-/

@[expose] public section

namespace Collatz.Bridge

open Finset Classical Powers

noncomputable section

def bag (n : ℕ) : Finset Word := univ.image (List.ofFn : Bits n → Word)

def weight (p : ℝ) (w : Word) : ℝ := p^(w.count true) * (1-p)^(w.length-w.count true)

def law (p : ℝ) (n : ℕ) (P : Word → Prop) := ∑ w ∈ bag n with P w, weight p w

variable {n : ℕ} {w : Word}

@[simp] lemma mem_bag : w ∈ bag n ↔ w.length = n := by
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  · intro h
    subst n
    exact mem_image.mpr ⟨w.get,mem_univ _,List.ofFn_get w⟩

lemma weight_append (p : ℝ) (u v : Word) :
    weight p (u++v) = weight p u * weight p v := by
  have h₁ : u.count true ≤ u.length := List.count_le_length
  have h₂ : v.count true ≤ v.length := List.count_le_length
  unfold weight
  rw [List.count_append,List.length_append,
    show u.length + v.length - (u.count true + v.count true) =
      u.length-u.count true + (v.length-v.count true) by omega,pow_add,pow_add]
  ring

lemma weight_reverse (p : ℝ) (w : Word) : weight p w.reverse = weight p w := by
  simp [weight]

lemma weight_nonneg {p : ℝ} (hp : Rates.Bias p) (w : Word) : 0 ≤ weight p w :=
  mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg hp.compl.1.le _)

lemma ofFn_start (b : Bool) (v : Bits n) :
    List.ofFn (startBit b v) = b :: List.ofFn v := by
  rw [List.ofFn_succ]
  simp [startBit]

lemma start_cases {P : Bits (n+1) → Prop} (h : ∀ b (v : Bits n), P (startBit b v))
    (v : Bits (n+1)) : P v := by
  have he : v = startBit (v 0) (fun i => v i.succ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [startBit]
  rw [he]
  exact h _ _

lemma ones_take (v : Bits n) (i : ℕ) (hi : i ≤ n) :
    ((List.ofFn v).take i).count true = ones v i := by
  induction n generalizing i with
  | zero => simp [show i=0 by omega]
  | succ n ih =>
    apply start_cases (P := fun a => ((List.ofFn a).take i).count true = ones a i) _ v
    intro b u
    cases i with
    | zero => simp
    | succ i =>
      have h : i ≤ n := by omega
      rw [ofFn_start,ones_startBit b u h,List.take_succ_cons,List.count_cons,ih u _ h]
      cases b <;> simp [Nat.add_comm]

lemma count_ofFn (v : Bits n) : (List.ofFn v).count true = Rates.count v := by
  have h := ones_take v n le_rfl
  rw [List.take_of_length_le (by simp)] at h
  exact h

lemma weight_ofFn (p : ℝ) (v : Bits n) :
    weight p (List.ofFn v) = Rates.wt p v := by
  rw [weight,count_ofFn,List.length_ofFn]
  rfl

lemma rise_take (D : Line) (v : Bits n) (i : ℕ) (hi : i ≤ n) :
    D.rise ((List.ofFn v).take i) = Rates.height D.q D.e v i := by
  rw [Line.rise,ones_take v _ hi,List.length_take,List.length_ofFn,min_eq_left hi]
  rfl

lemma rise_ofFn (D : Line) (v : Bits n) :
    D.rise (List.ofFn v) = Rates.height D.q D.e v n := by
  rw [Line.rise,count_ofFn,List.length_ofFn]
  rfl

theorem law_prob (p : ℝ) (n : ℕ) (P : Word → Prop) :
    law p n P = Rates.prob p (fun v : Bits n => P (List.ofFn v)) := by
  rw [law,sum_filter,bag,sum_image List.ofFn_injective.injOn,Rates.prob_sum]
  simp only [weight_ofFn]

lemma law_nonneg {p : ℝ} (hp : Rates.Bias p) (n : ℕ) (P : Word → Prop) :
    0 ≤ law p n P := sum_nonneg fun _ _ => weight_nonneg hp _

namespace Line

def atom (D : Line) (p : ℝ) (n : ℕ) (x : ℝ) := law p n fun w => D.rise w = x

def Q (D : Line) (p : ℝ) (n : ℕ) (x : ℝ) := law p n fun w => D.Up w ∧ D.rise w = x

def kernel (D : Line) (p : ℝ) (n : ℕ) (a b : ℝ) :=
  law p n fun w => D.Stays a w ∧ a + D.rise w = b

def levels (D : Line) (n : ℕ) := (bag n).image D.rise

end Line

end

end Collatz.Bridge
