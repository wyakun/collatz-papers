module

public import Records.Selection
public import Records.Run
public import Mathlib.Data.Int.Interval

/-! Enumerating local states by their time and two short pieces.
The original head is never listed. This version accepts witnesses
with either sign of the relative time difference. -/

@[expose] public section

namespace Collatz.B2

open Rates Function Finset Classical Filter Real Predictable

noncomputable section

variable {l d n J R g₀ r : ℕ} {q : ℝ}

def ending (r : ℕ) (x : Bits l) : Bits r := fun i =>
  if h : r ≤ l then x ⟨l-r+i.val,by have := i.isLt; omega⟩ else false

lemma ending_append (x : Bits l) (y : Bits r) :
    ending r (Fin.append x y) = y := by
  funext i
  rw [ending,dite_eq_left (by omega),show (⟨l+r-r+i.val,_⟩ : Fin (l+r)) = Fin.natAdd l i by
    ext; simp,Fin.append_right]

lemma ending_prob (hl : r ≤ l) (P : Bits r → Prop) :
    prob slope (fun x : Bits l => P (ending r x)) = prob slope P := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm] at ha
  subst l
  simp only [prob,E_append a r,ending_append,E_const]

abbrev Candidate := ℕ × ℕ × ℕ × ℤ

def startState (t : Candidate) : State := ⟨t.2.1,t.2.2.1,t.2.2.2⟩
def update (t : Candidate) (x : Bits l) := State.run (startState t) (ending t.1 x)

def radiusZ (J R : ℕ) := 3^J*(R+2)

def candidates (l J R : ℕ) : Finset Candidate :=
  range (l+1) ×ˢ range (J+1) ×ˢ range (J+1) ×ˢ
    Icc (-(radiusZ J R:ℤ)) (radiusZ J R:ℤ)

theorem candidates_card (l J R : ℕ) :
    (candidates l J R).card = (l+1)*((J+1)*((J+1)*(2*radiusZ J R+1))) := by
  simp only [candidates,card_product,card_range,Int.card_Icc]
  rw [show ((radiusZ J R:ℤ)+1 - -(radiusZ J R:ℤ)).toNat = 2*radiusZ J R+1 by omega]

def initial (X Z a e : ℕ) : State :=
  ⟨oddCount X a,oddCount Z e,alignedDifference X Z a e⟩

lemma candidate_mem {X Z a e : ℕ} (hl : r ≤ l) (hj : a+e ≤ J)
    (hr : |initialDifference X Z a e| ≤ (R:ℤ)) :
    (r,oddCount X a,oddCount Z e,alignedDifference X Z a e) ∈ candidates l J R := by
  have ht : |alignedDifference X Z a e| ≤ (radiusZ J R:ℤ) := by
    apply (alignment_bound X Z a e).trans
    unfold radiusZ
    push_cast
    gcongr
    norm_num
  simp only [candidates,mem_product,mem_range,mem_Icc]
  exact ⟨by omega,by have := oddCount_le X a; omega,by have := oddCount_le Z e; omega,
    abs_le.mp ht⟩

def largeHits (q : ℝ) (g₀ : ℕ) (t : Candidate) (x : Bits l) :=
  (update t x).i < (update t x).j + g₀ ∧ q ≤ (startState t).hits (ending t.1 x)

/-- The original input X runs for l+d bits. Its competing tail starts at
Z and runs for e+r+d bits. The two aligned pieces start at T^[h] X and Z.
The last condition asks for at least q mismatches or an adequate excess. -/
def competing (n J R g₀ : ℕ) (q : ℝ) (x : Bits l) (y : Bits d) : Prop :=
  ∃ X Z h a e r : ℕ,
    h+a+r = l ∧ a+e ≤ J ∧ |initialDifference (T^[h] X) Z a e| ≤ (R:ℤ) ∧
    bits X l = x ∧ bits (T^[l] X) d = y ∧
    T^[l+d] X = T^[e+r+d] Z ∧ oddCount X h + oddCount Z (e+r+d) = n ∧
    (q ≤ (initial (T^[h] X) Z a e).hits (ending r x) ∨
     oddCount X h + oddCount Z (e+r) + g₀ ≤ count x)

theorem competing_cover {x : Bits l} {y : Bits d} (h : competing n J R g₀ q x y) :
    covered (candidates l J R) update (fun x => ∃ t ∈ candidates l J R, largeHits q g₀ t x)
      n g₀ x y := by
  obtain ⟨X,Z,h,a,e,r,rfl,hj,hr,rfl,rfl,he,hn,hq⟩ := h
  let A := T^[h] X
  let s := initial A Z a e
  let t : Candidate := (r,s.i,s.j,s.b)
  have ht : t ∈ candidates (h+a+r) J R := candidate_mem (by omega : r ≤ h+a+r) hj hr
  have h₀ : s.holds (T^[a] A) (T^[e] Z) := rfl
  let x := bits X (h+a+r)
  have hx : ending r x = bits (T^[a] A) r := by
    unfold x A
    rw [append_bits,ending_append,Nat.add_comm h,iterate_add_apply]
  have hu : update t x = State.run s (bits (T^[a] A) r) := by
    change State.run s (ending r x) = _
    rw [hx]
  obtain ⟨ha,hb,hc⟩ := State.run_actual h₀ r
  rw [← hu] at ha hb hc
  have hi : count x = oddCount X h + (update t x).i := by
    unfold x
    rw [count_bits,oddCount_add,oddCount_add,hb,show s.i=oddCount A a by rfl,
      Nat.add_comm h a,iterate_add_apply,Nat.add_assoc]
  have hz : (update t x).j = oddCount Z (e+r) := by rw [hc,oddCount_add]; rfl
  by_cases hg : (update t x).j + g₀ ≤ (update t x).i
  · refine Or.inr ⟨t,ht,hg,T^[h+a+r] X,T^[e+r] Z,oddCount X h + oddCount Z (e+r),
      rfl,?_,?_,?_,?_⟩
    · rw [show T^[h+a+r] X = T^[r] (T^[a] A) by
          unfold A; rw [Nat.add_comm (h+a),iterate_add_apply,Nat.add_comm h a,iterate_add_apply],
        show T^[e+r] Z = T^[r] (T^[e] Z) by rw [Nat.add_comm,iterate_add_apply]]
      exact ha
    · rw [← iterate_add_apply,← iterate_add_apply,Nat.add_comm d (h+a+r),Nat.add_comm d (e+r)]
      exact he
    · change count x + (update t x).j = _ + (update t x).i
      omega
    rw [oddCount_add Z (e+r),← Nat.add_assoc] at hn
    exact hn
  refine Or.inl ⟨t,ht,lt_of_not_ge hg,?_⟩
  rcases hq with hq|hq
  · exact hq
  change oddCount X h + oddCount Z (e+r) + g₀ ≤ count x at hq
  omega

end
end Collatz.B2
