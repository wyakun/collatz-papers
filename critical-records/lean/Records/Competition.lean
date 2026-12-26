module

public import Records.State
public import Records.Replace

/-! Same-endpoint continuations in a cell. The state may be any function
of the past. Combining this with the short list of initial states costs
one factor for its cardinality, never a factor for the number of pasts. -/

@[expose] public section

namespace Collatz.B2

open Rates Rees Filter Finset Function Classical

noncomputable section

variable {l d : ℕ} {cs : List Cut} {B v : ℝ} {D n g₀ : ℕ}

def full (cs : List Cut) (n : ℕ) (x : Bits l) (y : Bits d) :=
  count x + count y = n ∧ cell cs n (num (Fin.append x y))

/-- The number b is the number of odd steps already charged to the
other side, including the depth removed before local alignment. -/
def meeting (n g₀ : ℕ) (x : Bits l) (y : Bits d) (s : State) :=
  s.j + g₀ ≤ s.i ∧ ∃ X Z b : ℕ, bits X d = y ∧ s.holds X Z ∧
    T^[d] X = T^[d] Z ∧ count x + s.j = b + s.i ∧ b + oddCount Z d = n

theorem meeting_image {x : Bits l} {y : Bits d} {s : State}
    (hf : full cs n x y) (hm : meeting n g₀ x y s) :
    g₀ ≤ s.extra ∧ s.extra ≤ count x ∧
    replaceable cs x (n-count x) s.extra (s.displacement (n-count x)) y := by
  obtain ⟨h₁,h₂⟩ := hf
  obtain ⟨hg,X,Z,b,rfl,hr,he,ha,hb⟩ := hm
  rw [count_bits] at h₁
  have hi : s.j ≤ s.i := by omega
  have hx : oddCount X d = n-count x := by omega
  have hz : oddCount Z d = n-count x+s.extra := by unfold State.extra; omega
  refine ⟨by unfold State.extra; omega, by unfold State.extra; omega,
    by rw [count_bits,hx],?_,bits Z d,by rw [count_bits,hz],?_⟩
  · rwa [show count x+(n-count x)=n by omega]
  rw [num_bits,num_bits]
  exact State.offset_eq hr hi hx hz he

theorem prefix_slice (free : ∀ j ≥ D, FreeAt B v j) (fit : Fits B v D l l d cs)
    (n : ℕ) (x : Bits l) :
    prob slope (fun y : Bits d => full cs n x y) ≤ cost cs := by
  apply le_trans _ (peel free (fit.lower (count_le x)) 0 (n-count x)
    (M (n-count x)*num x))
  apply prob_mono slope_bias
  rintro y ⟨h₁,h₂⟩
  have hy : count y = n-count x := by omega
  refine ⟨hy,?_⟩
  rw [num_append,hy] at h₂
  rwa [show M 0 = 1 by rfl, mul_one,show count x+(n-count x)+0=n by omega]

def covered {ι : Type} (S : Finset ι) (σ : ι → Bits l → State)
    (A : Bits l → Prop) (n g₀ : ℕ) (x : Bits l) (y : Bits d) :=
  A x ∨ ∃ i ∈ S, meeting n g₀ x y (σ i x)

lemma or_union_bound {ι : Type} (S : Finset ι) (A : Bits d → Prop)
    (f : ι → Bits d → Prop) :
    prob slope (fun y => A y ∨ ∃ i ∈ S, f i y) ≤
      prob slope A + ∑ i ∈ S, prob slope (f i) := by
  unfold prob
  rw [← E_sum,← E_add]
  apply E_mono slope_bias
  intro y
  have hnn (i : ι) (_ : i ∈ S) : (0:ℝ) ≤ if f i y then 1 else 0 := by split <;> norm_num
  by_cases ha : A y
  · simp only [ha,true_or,ite_true]
    exact le_add_of_nonneg_right (sum_nonneg hnn)
  simp only [ha,false_or,ite_false,zero_add]
  split
  · rename_i hex
    obtain ⟨i,hi,he⟩ := hex
    simpa only [he,ite_true] using single_le_sum hnn hi
  exact sum_nonneg hnn

/-- A candidate can prescribe a signed displacement and a nonnegative excess
after reading the prefix. They need not arise from a pair of trajectories. -/
def shiftCover {ι : Type} (cs : List Cut) (S : Finset ι) (g : ι → Bits l → ℕ)
    (z : ι → Bits l → ℤ) (A : Bits l → Prop) (n g₀ : ℕ) (x : Bits l) (y : Bits d) :=
  A x ∨ ∃ i ∈ S, g₀ ≤ g i x ∧ g i x ≤ count x ∧
    replaceable cs x (n-count x) (g i x) (z i x) y

lemma shiftCover_of_meeting {ι : Type} {S : Finset ι} {σ : ι → Bits l → State}
    {A : Bits l → Prop} {x : Bits l} {y : Bits d} {n g₀ : ℕ}
    (hf : full cs n x y) (h : covered S σ A n g₀ x y) :
    shiftCover cs S (fun i x => (σ i x).extra)
      (fun i x => (σ i x).displacement (n-count x)) A n g₀ x y := by
  rcases h with ha|⟨i,hi,hm⟩
  · exact Or.inl ha
  exact Or.inr ⟨i,hi,meeting_image hf hm⟩

/-- The cell volume multiplies the exceptional-prefix probability and
the entire same-time replacement sum. -/
theorem displacement_bound (free : ∀ j ≥ D, FreeAt B v j) (fit : Fits B v D l l d cs)
    {ι : Type} (S : Finset ι) (g : ι → Bits l → ℕ) (z : ι → Bits l → ℤ)
    (A : Bits l → Prop) (n g₀ : ℕ) (P : Bits (l+d) → Prop)
    (hc : ∀ x y, P (Fin.append x y) → full cs n x y ∧ shiftCover cs S g z A n g₀ x y) :
    prob slope P ≤ (prob slope A + S.card * odds^g₀) * (3^cs.length * volume cs) := by
  let R (i : ι) (x : Bits l) (y : Bits d) :=
    g₀ ≤ g i x ∧ g i x ≤ count x ∧
      replaceable cs x (n-count x) (g i x) (z i x) y
  have hp (x : Bits l) : prob slope (fun y : Bits d => P (Fin.append x y)) ≤
      cost cs * (if A x then 1 else 0) + ∑ i ∈ S, prob slope (R i x) := by
    have hA : prob slope (fun y : Bits d => A x ∧ full cs n x y) ≤
        cost cs * (if A x then 1 else 0) := by
      by_cases ht : A x
      · simpa [ht] using prefix_slice free fit n x
      simp [ht]
    apply le_trans _ ((or_union_bound S (fun y => A x ∧ full cs n x y)
      (fun i => R i x)).trans (add_le_add hA le_rfl))
    apply prob_mono slope_bias
    intro y hy
    obtain ⟨hf,h⟩ := hc x y hy
    rcases h with ha|⟨i,hi,hm⟩
    · exact Or.inl ⟨ha,hf⟩
    exact Or.inr ⟨i,hi,hm⟩
  rw [prob,E_append]
  change E slope (fun x : Bits l => prob slope (fun y : Bits d => P (Fin.append x y))) ≤ _
  apply (E_mono slope_bias hp).trans
  rw [E_add,E_mul,E_sum]
  have hb : ∑ i ∈ S, E slope (fun x : Bits l => prob slope (R i x)) ≤
      ∑ _i ∈ S, odds^g₀ * cost cs := by
    apply sum_le_sum
    intro i _
    exact past_bound free fit (fun x => n-count x) (g i) (z i)
  apply (add_le_add le_rfl hb).trans
  rw [sum_const,nsmul_eq_mul]
  unfold cost prob
  exact le_of_eq (by ring)

/-- Apply the displacement bound to genuine meetings of trajectories. -/
theorem competition (free : ∀ j ≥ D, FreeAt B v j) (fit : Fits B v D l l d cs)
    {ι : Type} (S : Finset ι) (σ : ι → Bits l → State)
    (A : Bits l → Prop) (n g₀ : ℕ) (P : Bits (l+d) → Prop)
    (hc : ∀ x y, P (Fin.append x y) → full cs n x y ∧ covered S σ A n g₀ x y) :
    prob slope P ≤ (prob slope A + S.card * odds^g₀) * (3^cs.length * volume cs) := by
  apply displacement_bound free fit S (fun i x => (σ i x).extra)
    (fun i x => (σ i x).displacement (n-count x)) A n g₀
  intro x y hp
  obtain ⟨hf,hm⟩ := hc x y hp
  exact ⟨hf,shiftCover_of_meeting hf hm⟩

/-- The bound at arbitrary precision constants supplied by Corollary 6.10 of Fourier--Rees. -/
theorem competition_law (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) {B : ℝ} (hb : 0 < B) :
    ∃ v : ℝ, 0 < v ∧ ∃ D : ℕ, ∀ {l d : ℕ} {cs : List Cut},
      Fits B v D l l d cs → ∀ {ι : Type} (S : Finset ι) (σ : ι → Bits l → State)
      (A : Bits l → Prop) (n g₀ : ℕ) (P : Bits (l+d) → Prop),
      (∀ x y, P (Fin.append x y) → full cs n x y ∧ covered S σ A n g₀ x y) →
      prob slope P ≤ (prob slope A + S.card * odds^g₀) * (3^cs.length * volume cs) := by
  obtain ⟨v,hv,h⟩ := free_at_large lines logs hb
  obtain ⟨D,hD⟩ := eventually_atTop.mp h
  refine ⟨v,hv,D,?_⟩
  intro l d cs fit ι S σ A n g₀ P h
  exact competition hD fit S σ A n g₀ P h

end
end Collatz.B2
