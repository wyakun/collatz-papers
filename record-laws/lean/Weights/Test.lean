module

public import Weights.Entropy

/-! Running the finite history test one bit at a time. Residues are represented by their least nonnegative values. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates

def depth : ℕ := 13
def modulus : ℕ := 3^depth
def half (r : ℕ) : ℕ := ((r+(r%2)*modulus)/2)%modulus
def child (r : ℕ) (b : Bool) : ℕ := half (if b then 3*r+1 else r)

def route {n : ℕ} (r : ℕ) (w : Bits n) : ℕ → ℕ
  | 0 => r
  | i+1 => child (route r w i) (if h : i<n then w ⟨i,h⟩ else false)

def pass (r : ℕ) (h : ℝ) : Prop := r < modulus ∧ r%3 ≠ 0 ∧ table depth r < h

def test {n : ℕ} (r : ℕ) (h : ℝ) (w : Bits n) :=
  ∀ i ≤ n, pass (route r w i) (flow h w i)

variable {r i j n m : ℕ} {h y b : ℝ} {w : Bits n}

lemma pass.floor (a : pass r h) : 1/4 < h := (table_floor 12 a.2.1).trans_lt a.2.2
lemma pass.pos (a : pass r h) : 0 < h := lt_trans (by norm_num) a.floor
lemma test.start (a : test r h w) : pass r h := a 0 (Nat.zero_le _)
lemma test.last (a : test r h w) : pass (route r w n) (flow h w n) := a n le_rfl
lemma test.live (a : test r h w) : B2.live (1/4) h w := fun i _ hi => (a i hi).floor.le

lemma route_left (r : ℕ) (x : Bits m) (y : Bits n) (hi : i ≤ m) :
    route r (Fin.append x y) i = route r x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [route,route,ih (by omega),dite_eq_left (by omega),dite_eq_left (show i<m from hi),
      show (⟨i,by omega⟩ : Fin (m+n)) = Fin.castAdd n (⟨i,hi⟩ : Fin m) from rfl,
      Fin.append_left]

lemma route_right (r : ℕ) (x : Bits m) (y : Bits n) (hi : i ≤ n) :
    route r (Fin.append x y) (m+i) = route (route r x m) y i := by
  induction i with
  | zero => exact route_left r x y le_rfl
  | succ i ih =>
    rw [← Nat.add_assoc,route,route,ih (by omega),dite_eq_left (by omega),
      dite_eq_left (show i<n from hi),show (⟨m+i,by omega⟩ : Fin (m+n)) =
      Fin.natAdd m (⟨i,hi⟩ : Fin n) from rfl,Fin.append_right]

lemma test_append {x : Bits m} {z : Bits n} :
    test r h (Fin.append x z) ↔ test r h x ∧ test (route r x m) (flow h x m) z := by
  constructor
  · intro p
    constructor
    · intro i hi
      simpa only [route_left r x z hi,flow_left x z hi] using p i (by omega)
    · intro i hi
      simpa only [route_right r x z hi,flow_right x z hi] using p (m+i) (by omega)
  rintro ⟨a,b⟩ i hi
  rcases le_or_gt i m with he|he
  · rw [route_left r x z he,flow_left x z he]
    exact a _ he
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he.le
  rw [route_right r x z (by omega),flow_right x z (by omega)]
  exact b _ (by omega)

def single (b : Bool) : Bits 1 := fun _ => b

lemma one_mean (q : ℝ) (f : Bits 1 → ℝ) :
    E q f = q*f (single true) + (1-q)*f (single false) := by
  rw [E_step (n := 0)]
  have ht (a : Bool) : (fun w : Bits 0 => f (Powers.startBit a w)) =
      fun _ => f (single a) := by
    funext u
    congr 1
    funext i
    fin_cases i
    rfl
  rw [ht,ht,E_const,E_const]

@[simp] lemma step_r (r : ℕ) (b : Bool) : route r (single b) 1 = child r b := by
  simp [route,single]
@[simp] lemma step_l (h : ℝ) : flow h (single false) 1 = h/2 := by
  simp [flow,input,single]
@[simp] lemma step_rh (h : ℝ) : flow h (single true) 1 = (3*h+1)/2 := by
  norm_num [flow,input,single]

lemma one_tilt (b : Bool) :
    (if b then Rates.slope else 1-Rates.slope) * exp (-P * level (single b) 1) =
    price theta := by
  have ht : wt slope (single b) = if b then Rates.slope else 1-Rates.slope := by
    cases b <;> simp [wt,count,ones_succ,single]
  rw [← ht,tilt_bit,pow_one,mul_assoc,← exp_add,neg_mul,add_neg_cancel,exp_zero,mul_one]

end
end Collatz.Weights
