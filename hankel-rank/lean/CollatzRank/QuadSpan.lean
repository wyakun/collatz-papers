module

public import CollatzRank.ShiftSpace

/-! The quadratic threshold. The extra coordinate c evolves linearly over the
original shift space. Only products with one ordinary factor are required. -/

@[expose] public section
namespace CollatzRank
open Polynomial Submodule
noncomputable section

def quadLength (k : ℕ) := k*(k+3)/2

theorem quadLength_card (k : ℕ) :
    Fintype.card (Fin k ⊕ Sym2 (Fin k)) = quadLength k := by
  rw [Fintype.card_sum, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, quadLength, show k*(k+3) = (k+1)*k+2*k by ring]
  omega

variable {K ι : Type*} [Field K]

def pairedTail (v : ι → ℕ → K) (c : ℕ → K) : ι ⊕ Sym2 ι → ℕ → K :=
  Sum.elim (fun i => c * v i) (Sym2.lift ⟨fun i j => v i * v j, fun _ _ => mul_comm _ _⟩)

def quadSpan (v : ι → ℕ → K) (c : ℕ → K) :=
  span K (Set.range (pairedTail v c))

variable {v : ι → ℕ → K} {c : ℕ → K}

theorem quad_left {w : ℕ → K} (hw : w ∈ span K (Set.range v)) (a : ℕ → K)
    {W : Submodule K (ℕ → K)} (ha : ∀ i, a * v i ∈ W) : a * w ∈ W := by
  induction hw using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact ha i
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul b y _ hy => rw [mul_smul_comm]; exact smul_mem _ b hy

theorem quad_c (c : ℕ → K) {w : ℕ → K} (hw : w ∈ span K (Set.range v)) :
    c*w ∈ quadSpan v c := by
  apply quad_left hw
  intro i
  exact subset_span (Set.mem_range_self (f := pairedTail v c) (.inl i))

theorem quad_prod (c : ℕ → K) {w z : ℕ → K} (hw : w ∈ span K (Set.range v))
    (hz : z ∈ span K (Set.range v)) : w*z ∈ quadSpan v c := by
  apply quad_left hz
  intro i
  rw [mul_comm]
  apply quad_left hw
  intro j
  exact subset_span (Set.mem_range_self (f := pairedTail v c) (.inr s(i,j)))

theorem quad_closed (hv : ClosedShift (span K (Set.range v)))
    {a : K} (hc : forward K c - a • c ∈ span K (Set.range v)) :
    ClosedShift (quadSpan v c) := by
  have h (i : ι) := hv (subset_span (Set.mem_range_self (f := v) i))
  apply closedShift_range
  rintro (i|p)
  · change forward K c * forward K (v i) ∈ quadSpan v c
    have hm := quad_prod c hc (h i)
    rw [sub_mul,smul_mul_assoc] at hm
    have ht := (quadSpan v c).add_mem hm ((quadSpan v c).smul_mem a (quad_c c (h i)))
    rwa [sub_add_cancel] at ht
  · exact Sym2.inductionOn p fun i j => quad_prod c (h i) (h j)

theorem quad_initial {k : ℕ} {v : Fin k → ℕ → K}
    (hv : ClosedShift (span K (Set.range v))) {a : K}
    (hc : forward K c - a • c ∈ span K (Set.range v))
    {w : ℕ → K} (hw : w ∈ quadSpan v c)
    (h0 : ∀ t < quadLength k, w t = 0) : w = 0 := by
  apply (quad_closed hv hc).zero_of_initial hw
  rwa [quadLength_card]

theorem quadLength_add {d k N : ℕ} (h : k ≤ d) (hN : quadLength d ≤ N) :
    quadLength k ≤ N-d+k := by
  have hs : k*(k+1) ≤ d*(d+1) := Nat.mul_le_mul h (Nat.succ_le_succ h)
  simp only [quadLength] at *
  rw [show k*(k+3) = k*(k+1)+2*k by ring]
  rw [show d*(d+3) = d*(d+1)+2*d by ring] at hN
  omega

end
end CollatzRank
