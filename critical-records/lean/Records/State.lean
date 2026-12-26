module

public import Records.Alignment
public import Records.Drift
public import Records.Numerator

/-! An integer realization of the aligned comparison. The state and its
update are total, including on words with no competing history. -/

@[expose] public section

namespace Collatz.B2

open Function Rates Powers Predictable Real

structure State where
  i : ℕ
  j : ℕ
  b : ℤ

namespace State

def holds (s : State) (x z : ℕ) :=
  (3:ℤ)^s.i*z - 3^s.j*x = s.b

def gate (s : State) : Bool := decide (s.b % 2 = 1)

def other (s : State) (a : Bool) := if gate s then !a else a

def step (s : State) (a : Bool) : State :=
  let b := other s a
  let i := s.i + a.toNat
  let j := s.j + b.toNat
  ⟨i, j, ((3:ℤ)^(a.toNat+b.toNat) * s.b + 3^i*b.toNat - 3^j*a.toNat)/2⟩

def run : {n : ℕ} → State → Bits n → State
  | 0, s, _ => s
  | n+1, s, w => run (n := n) (step s (w 0)) (fun j => w j.succ)

def bit (x : ℕ) := decide (x%2=1)

theorem read {s : State} {x z : ℕ} (h : s.holds x z) :
    s.other (bit x) = bit z := by
  unfold other gate bit
  unfold holds at h
  simp only [decide_eq_true_eq,← h,mismatch]
  by_cases he : x%2 = z%2
  · simp [he]
  by_cases hx : x%2 = 1
  · have hz : z%2 ≠ 1 := by omega
    simp [hx,hz,Ne.symm hz]
  have hz : z%2 = 1 := by omega
  simp [hx,hz]

lemma affine_bit (x : ℕ) :
    2*(T x:ℤ) = (3:ℤ)^(bit x).toNat * x + (bit x).toNat := by
  by_cases h : x%2 = 1
  · simp [bit,h]
    exact_mod_cast double_T_odd h
  simp [bit,h]
  exact_mod_cast double_T_even (show x%2 = 0 by omega)

theorem step_holds {s : State} {x z : ℕ} (h : s.holds x z) :
    (step s (bit x)).holds (T x) (T z) := by
  simp only [holds,step,read h]
  symm
  apply Int.ediv_eq_of_eq_mul_right (by norm_num)
  rw [← h,pow_add,pow_add,pow_add]
  linear_combination
    -(3:ℤ)^s.i * 3^(bit x).toNat * affine_bit z +
    (3:ℤ)^s.j * 3^(bit z).toNat * affine_bit x

lemma count_first (x n : ℕ) :
    oddCount x (n+1) = (bit x).toNat + oddCount (T x) n := by
  rw [Nat.add_comm n,oddCount_add,iterate_one]
  have : oddCount x 1 = (bit x).toNat := by
    by_cases h : x%2=1
    · simp [oddCount,bit,h]
    simp [oddCount,bit,show x%2=0 by omega]
  rw [this]

theorem run_actual {s : State} {x z : ℕ} (h : s.holds x z) (n : ℕ) :
    let t := run s (bits x n)
    t.holds (T^[n] x) (T^[n] z) ∧
    t.i = s.i + oddCount x n ∧ t.j = s.j + oddCount z n := by
  induction n generalizing s x z with
  | zero => simp [run,oddCount,h]
  | succ n ih =>
    have ht : (fun j : Fin n => bits x (n+1) j.succ) = bits (T x) n := by
      funext j
      simp [bits,iterate_succ_apply]
      rfl
    simp only [run,ht,show bits x (n+1) 0 = bit x by rfl,iterate_succ_apply]
    obtain ⟨h₁,h₂,h₃⟩ := ih (step_holds h)
    refine ⟨h₁,?_,?_⟩
    · rw [h₂,count_first]
      simp only [step,Nat.add_assoc]
    · rw [h₃,count_first]
      simp only [step,read h,Nat.add_assoc]

noncomputable section

def drift (s : State) : ℝ := (s.j:ℝ) - s.i

def hits {n : ℕ} (s : State) (w : Bits n) :=
  sumOn gate step (fun _ => 1) s w

theorem run_drift {n : ℕ} (s : State) (w : Bits n) :
    (run s w).drift - s.drift = sumOn gate step Predictable.sign s w := by
  induction n generalizing s with
  | zero => simp [run,sumOn]
  | succ n ih =>
    rw [run,sumOn,← ih]
    have ht : (step s (w 0)).drift - s.drift =
        if gate s then Predictable.sign (w 0) else 0 := by
      unfold drift step other Predictable.sign
      cases gate s <;> cases w 0 <;> simp
    linarith

theorem drift_tail {q a : ℝ} (hp : Bias q) (ha : 0 < a) (hx : xi q a < 1)
    (s : State) (n : ℕ) (L m : ℝ) :
    prob q (fun w : Bits n => -L ≤ (run s w).drift - s.drift ∧ m ≤ s.hits w) ≤
      exp (a*L + log (xi q a)*m) := by
  simp_rw [run_drift]
  exact Predictable.tail gate step hp ha hx s n L m

end

/-- Negative drift gives this many extra ones in the remaining string. -/
def extra (s : State) := s.i - s.j

def displacement (s : State) (k : ℕ) : ℤ :=
  3^(k+s.extra)*s.b / 3^s.i

theorem offset_eq {s : State} {x z d k : ℕ} (h : s.holds x z)
    (hi : s.j ≤ s.i) (hx : oddCount x d = k) (hz : oddCount z d = k+s.extra)
    (he : T^[d] x = T^[d] z) :
    (offset x d:ℤ) = offset z d + s.displacement k := by
  have H : 3^k*x + offset x d = 3^(k+s.extra)*z + offset z d := by
    rw [← hx,show oddCount x d+s.extra = oddCount z d by omega,
      ← affine,← affine,he]
  have h₁ : (3:ℤ)^k*x + offset x d = 3^(k+s.extra)*z + offset z d := by exact_mod_cast H
  have h₂ : (3:ℤ)^(k+s.extra)*3^s.j = 3^s.i*3^k := by
    rw [← pow_add,← pow_add,show k+s.extra+s.j=s.i+k by unfold extra; omega]
  have hd : (3:ℤ)^(k+s.extra)*s.b = 3^s.i*((offset x d:ℤ)-offset z d) := by
    rw [← h]
    linear_combination -(3:ℤ)^s.i * h₁ - (x:ℤ) * h₂
  unfold displacement
  rw [Int.ediv_eq_of_eq_mul_right (by positivity) hd]
  ring

end State
end Collatz.B2
