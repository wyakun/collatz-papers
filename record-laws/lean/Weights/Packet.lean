module

public import Weights.Wire

/-! A small checker for the parameters of the direct integer check. Each term
in the packet is a rounded integer or an exact threshold. Reduction of the
Boolean predicate only needs natural arithmetic, including powers of degree
at most 84 in the rounding test. See checks/packet.py for the actual numbers. -/

@[expose] public section

namespace Collatz.Weights
namespace Grid

noncomputable section

def rounded (x y e z : ℕ) : Bool :=
  decide (x ≤ z^e*y) && (decide (z = 0) || decide ((z-1)^e*y < x))

theorem rounded_iff {x y e z : ℕ} (hy : 0 < y) (he : e ≠ 0) :
    rounded x y e z = true ↔ z = ceilRoot x y e := by
  simp only [rounded,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    ← ceilRoot_iff hy he,← not_le]
  omega

def packetLength := 1152*20+9+128

/-- Check the entries of the checker header, in their order on the wire. -/
def packetEntry (j : ℕ) : ℕ :=
  if j < 23040 then
    if j%20 < 10 then coefficient (j/20+1) (j%20)
    else tip (j/20+1) (j%20-9)
  else if j < 23049 then tailWeight (j-23040) else allowable (1025+(j-23049))

def entryTest (j z : ℕ) : Bool :=
  if j < 23040 then
    if j%20 < 10 then
      let k := j%20
      rounded ((pu*gu^k)^84 * wall (j/20)^41)
        ((den^k)^84 * (3*mesh (j/20))^41) 84 z
    else
      let w := wall (j/20+1)
      let d := divAt (j%20-9)
      if 128*d < w then rounded ((25*w - 8*d)*val) (25*w) 1 z
      else decide (z = 0)
  else if j < 23049 then
    let k := j-23040
    rounded (gu^k*den) (den^k) 1 z
  else decide (z = allowable (1025+(j-23049)))

theorem entryTest_iff (j z : ℕ) : entryTest j z = true ↔ z = packetEntry j := by
  unfold entryTest packetEntry
  have hd : 0 < den := by decide
  have hm : 0 < mesh (j/20) := by unfold mesh; positivity
  have hw : 0 < wall (j/20+1) := by unfold wall; positivity
  dsimp only
  split
  · split
    · exact rounded_iff (by positivity) (by decide)
    · rw [tip]
      split
      · exact rounded_iff (by positivity) (by decide)
      · simp only [decide_eq_true_eq]
  split
  · exact rounded_iff (by positivity) (by decide)
  · simp only [decide_eq_true_eq]

def atWord : ℕ → ℕ → ℕ
  | 0, v => v % 2^64
  | n+1, v => atWord n (v / 2^64)

theorem atWord_eq (j v : ℕ) : atWord j v = v / 2^(64*j) % 2^64 := by
  induction j generalizing v with
  | zero => simp [atWord]
  | succ j ih =>
    rw [atWord,ih,Nat.div_div_eq_div_mul,Nat.mul_succ,Nat.add_comm (64*j),pow_add]

def packetTest : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, i, v => entryTest i (v % 2^64) && packetTest n (i+1) (v / 2^64)

theorem packet_correct {n i v : ℕ} (h : packetTest n i v = true) :
    ∀ j < n, atWord j v = packetEntry (i+j) := by
  induction n generalizing i v with
  | zero => simp
  | succ n ih =>
    rw [packetTest,Bool.and_eq_true,entryTest_iff] at h
    intro j hj
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [atWord,show i+(j+1) = i+1+j by omega]
      exact ih h.2 j (by omega)

end

end Grid
end Collatz.Weights
