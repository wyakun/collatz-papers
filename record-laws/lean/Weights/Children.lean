module

public import Weights.Coding
public import Weights.Entropy
public import Histories.Weights

/-! Sibling durations, normalized jumps and the least-representative lift. A change of scale cancels the jump in the comparison of siblings. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Histories Rates
variable {n x y z r : ℕ} {s u : ℝ}

/-- The lift number used on the ternary row is the dyadic lift of the start. -/
theorem lifting (hn : 0 < n) (hx : x ∈ labels (n+1)) (hz : z ∈ labels n)
    (he : parent n x = U^[n] z) :
    dur n x = dur n z ∧ x = z + 2^(dur n z + 1) * liftNo n x := by
  have a := (mem_labels.mp hx).1.prefix hn
  have b := (mem_labels.mp hz).1
  have hu : bias n x = bias n z := by
    rw [a.2.1,b.2.1,table_period (parent_mod n x),he]
  have hy : (U^[n] z:ℝ) + 2*3^n*liftNo n x = U^[n] x := by
    rw [← he]
    exact_mod_cast parent_eq n x
  rw [bias,bias] at hu
  have eq : Histories.gain n x*x =
      Histories.gain n z*(z+2^(dur n z+1)*(liftNo n x:ℝ)) := by
    rw [mul_add,← mul_assoc (Histories.gain n z),
      show Histories.gain n z * 2^(dur n z+1) = 2*3^n by rw [Histories.gain,pow_succ]; field_simp]
    linarith only [hu,hy]
  rw [Histories.gain,Histories.gain,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)] at eq
  have e : (2:ℝ)^dur n z*x =
      2^dur n x*((z:ℝ)+2^(dur n z+1)*liftNo n x) := by
    apply mul_left_cancel₀ (show (3:ℝ)^n ≠ 0 by positivity)
    linear_combination eq
  have ho : (z+2^(dur n z+1)*liftNo n x)%2=1 := by
    rw [pow_succ',mul_assoc]
    have := b.1
    omega
  obtain ⟨h₁,h₂⟩ := dyadic_unique a.1 ho
    (show 2^dur n z*x = 2^dur n x*(z+2^(dur n z+1)*liftNo n x) by exact_mod_cast e)
  exact ⟨h₂.symm,h₁⟩

lemma parent_label (hn : 0 < n) (hx : x ∈ labels (n+1)) :
    ∃ z ∈ labels n, parent n x = U^[n] z := by
  have h := parent_active hn hx
  obtain ⟨z,hz,he⟩ := row_exists (mem_rows.mp (mem_active.mp h).1).2 (mem_active.mp h).2
  exact ⟨z,mem_labels'.mpr ⟨hz,by rwa [he]⟩,he.symm⟩

theorem siblings (hn : 0 < n) (hx : x ∈ children n r) (hy : y ∈ children n r) :
    dur n x = dur n y := by
  obtain ⟨hx,h⟩ := mem_children.mp hx
  obtain ⟨hy,h'⟩ := mem_children.mp hy
  obtain ⟨z,hz,he⟩ := parent_label hn hx
  exact (lifting hn hx hz he).1.trans
    (lifting hn hy hz (h'.trans (h.symm.trans he))).1.symm

lemma margin_weight (hx : x ∈ labels (n+1)) :
    Histories.margin (n+1) x = weight n x * 2^dur n x / 3^(n+1) := by
  rw [Histories.margin,ite_eq_left (mem_labels.mp hx).1,Histories.gain,dur_succ,pow_add,
    weight,delta,lastGap]
  field_simp
  rw [pow_add]
  ring

lemma earlier_margin (hn : 0 < n) (hx : x ∈ children n r) (hy : y ∈ children n r)
    (h : weight n x ≤ weight n y) :
    Histories.margin (n+1) x ≤ Histories.margin (n+1) y := by
  rw [margin_weight (mem_children.mp hx).1,margin_weight (mem_children.mp hy).1,
    siblings hn hx hy]
  gcongr

theorem neighbour (hn : 0 < n) (hx : x ∈ children n r) (ho : x ∉ fresh n) :
    ∃ y ∈ children n r, y ∈ fresh n ∧ dur (n+1) y ≤ dur (n+1) x + 1 ∧
      Histories.margin (n+1) x ≤ Histories.margin (n+1) y := by
  have hp := gap_pos (mem_labels.mp (mem_children.mp hx).1).1.1 n
  let b := if lastGap n x = 1 then 2 else 1
  have hb : 0 < b ∧ b ≠ lastGap n x ∧
      (b ≤ lastGap n x ∨ b = lastGap n x + 1 ∧ b%2=0) := by unfold b; split <;> omega
  obtain ⟨y,hy,hg,hw⟩ := earlier_child hn hx hb.1 hb.2.2
  refine ⟨y,hy,?_,?_,earlier_margin hn hx hy hw⟩
  · by_contra he
    exact hb.2.1 (hg.symm.trans (congrArg (lastGap n) (unique_old hn hy hx he ho)))
  rw [dur_succ,dur_succ,siblings hn hy hx]
  unfold lastGap at *
  omega

end
end Collatz.Weights
