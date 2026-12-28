module

public import Histories.BitSize

/-! An integer cost model for one row. Each primitive contributes one operation and records the size of its result via a running maximum.
Loop control, copying, the counter and the maximum itself are free. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

structure Meter (α : Type) where
  out : α
  ops : ℕ
  high : ℕ

instance meterMonad : Monad Meter where
  pure v := ⟨v,0,0⟩
  bind u f := let v := f u.out; ⟨v.out, u.ops + v.ops, max u.high v.high⟩

def plusOp (x y : ℕ) : Meter ℕ := ⟨x+y,1,x+y⟩
def minusOp (x y : ℕ) : Meter ℕ := ⟨x-y,1,x-y⟩
def timesOp (x y : ℕ) : Meter ℕ := ⟨x*y,1,x*y⟩
def divOp (x y : ℕ) : Meter ℕ := ⟨x/y,1,x/y⟩
def parityOp (x : ℕ) : Meter ℕ := ⟨x%2,1,x%2⟩
def shiftOp (x s : ℕ) : Meter ℕ := ⟨x*2^s,1,x*2^s⟩
def selectOp (x y yes no : ℕ) : Meter ℕ := ⟨if x=y then yes else no,1,if x=y then yes else no⟩
def minOp (x y : ℕ) : Meter ℕ := ⟨min x y,1,min x y⟩

def countedThree : ℕ → Meter ℕ
  | 0 => pure 1
  | n+1 => do timesOp (← countedThree n) 3

def countedClock : ℕ → ℕ → Meter (ℕ × ℕ)
  | 0, x => pure (x,0)
  | s+1, x => do
    let p ← countedClock s x
    let b ← parityOp p.1
    let c ← timesOp 2 b
    let f ← plusOp c 1
    let v ← timesOp f p.1
    let w ← plusOp v b
    let h ← divOp w 2
    let j ← plusOp p.2 b
    pure (h,j)

/-- All trials replay the full clock. Even the rejected ones compute a price. -/
def countedBid (k y p a : ℕ) : Meter ℕ := do
  let n ← plusOp k 1
  let s ← plusOp n a
  let t ← timesOp 3 k
  let c ← countedThree n
  let den ← shiftOp c t
  let top ← shiftOp p s
  let z ← divOp top den
  let path ← countedClock s z
  let r ← timesOp 3 n
  let e ← minusOp r s
  let u ← timesOp c z
  let q ← shiftOp u e
  let prev ← timesOp 8 p
  let b ← parityOp z
  let b₁ ← selectOp path.2 n q prev
  let b₂ ← selectOp path.1 y b₁ prev
  selectOp b 1 b₂ prev

def countedSweep (k y p : ℕ) : ℕ → Meter ℕ
  | 0 => timesOp 8 p
  | a+1 => do
    let r ← countedSweep k y p a
    let q ← countedBid k y p a
    minOp r q

def countedNext (k y p : ℕ) : Meter ℕ := do
  let n ← plusOp k 1
  let m ← timesOp 2 n
  countedSweep k y p m

def countedRow : ℕ → ℕ → Meter ℕ
  | 0, y => pure y
  | k+1, y => do countedNext k y (← countedRow k y)

lemma counted_three (n : ℕ) : (countedThree n).out = 3^n ∧ (countedThree n).ops = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [countedThree,pow_succ]
    dsimp only [Bind.bind,meterMonad,timesOp]
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

lemma shortcut_arithmetic (x : ℕ) :
    ((2*(x%2)+1)*x + x%2)/2 = T x := by
  have h : x%2=0 ∨ x%2=1 := by omega
  rcases h with h|h <;> simp [T,h]

lemma counted_clock (s x : ℕ) : (countedClock s x).out = traceClock s x ∧
    (countedClock s x).ops = 7*s := by
  induction s with
  | zero => exact ⟨rfl,rfl⟩
  | succ s ih =>
    rw [countedClock,traceClock]
    dsimp only [Bind.bind,Pure.pure,meterMonad,parityOp,plusOp,timesOp,divOp]
    rw [ih.1,ih.2,shortcut_arithmetic]
    exact ⟨rfl,by omega⟩

lemma selected_price (u : ℕ × ℕ) (z y n q prev : ℕ) :
    (if z%2=1 then if u.1=y then if u.2=n then q else prev else prev else prev) =
    if z%2=1 ∧ u=(y,n) then q else prev := by
  obtain ⟨a,b⟩ := u
  by_cases h : z%2=1
  · by_cases h' : a=y <;> simp [h,h']
  · simp [h]

lemma counted_bid (k y p a : ℕ) :
    (countedBid k y p a).out = bid k y p (k+1+a) ∧
    (countedBid k y p a).ops = 15+(k+1)+7*(k+1+a) := by
  simp only [countedBid,(counted_three _).1,(counted_three _).2,(counted_clock _ _).1,
    (counted_clock _ _).2,Bind.bind,plusOp,
    minusOp,timesOp,divOp,parityOp,shiftOp,selectOp]
  constructor
  · rw [mul_comm p (2^(k+1+a))]
    dsimp only [bid,price,guess]
    exact selected_price (traceClock (k+1+a) (guess k p (k+1+a)))
      (guess k p (k+1+a)) y _ (price (k+1) (guess k p (k+1+a)) (k+1+a)) (8*p)
  · omega

variable {p : ℕ}

lemma sweep_out (k y p j t : ℕ) :
    t ≤ (countedSweep k y p j).out ↔
      t ≤ 8*p ∧ ∀ a ∈ range j, t ≤ bid k y p (k+1+a) := by
  induction j with
  | zero => simp [countedSweep,timesOp]
  | succ j ih =>
    rw [countedSweep]
    dsimp only [Bind.bind,meterMonad,minOp]
    rw [(counted_bid _ _ _ _).1]
    rw [le_min_iff,ih,range_add_one,forall_mem_insert]
    tauto

lemma sweep_ops (k y p j : ℕ) :
    2*(countedSweep k y p j).ops + 7*j =
    2 + 2*j*(16+8*(k+1)) + 7*j^2 := by
  induction j with
  | zero => simp [countedSweep,timesOp]
  | succ j ih =>
    rw [countedSweep]
    dsimp only [Bind.bind,meterMonad,minOp]
    rw [(counted_bid _ _ _ _).2]
    linarith only [ih]

lemma counted_next_out (k y p : ℕ) :
    (countedNext k y p).out = nextRow k y p := by
  have he (t : ℕ) : t ≤ (countedNext k y p).out ↔ t ≤ nextRow k y p := by
    dsimp only [countedNext,Bind.bind,meterMonad,plusOp,timesOp]
    erw [sweep_out,nextRow,Finset.le_min'_iff]
    simp only [trials,forall_mem_insert,forall_mem_image]
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

lemma counted_next_ops (k y p : ℕ) :
    (countedNext k y p).ops = 3+25*(k+1)+30*(k+1)^2 := by
  dsimp only [countedNext,Bind.bind,meterMonad,plusOp,timesOp]
  linarith only [sweep_ops k y p (2*(k+1))]

theorem counted_correct (n y : ℕ) : (countedRow n y).out = row n y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [countedRow,row]
    dsimp only [Bind.bind,meterMonad]
    rw [counted_next_out,ih]

theorem counted_exact (n y : ℕ) :
    2*(countedRow n y).ops = 20*n^3+55*n^2+41*n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [countedRow]
    dsimp only [Bind.bind,meterMonad]
    rw [counted_next_ops]
    linarith only [ih]

theorem counted_cubic (n y : ℕ) : (countedRow n y).ops ≤ 58*n^3 := by
  have h : n ≤ n^2 := by nlinarith [Nat.le_mul_self n]
  have h' : n^2 ≤ n^3 := by nlinarith [Nat.mul_le_mul_left n h]
  linarith only [counted_exact n y,h,h']

end
end Collatz.Histories

