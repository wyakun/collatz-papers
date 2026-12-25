module

public import Collatz.IntegerWindow.Slices

/-!
# Relative integer counts on arbitrary translated intervals

Write λ = L / 2^S. The two inequalities in FitsInterval express
3^h 2^p max(1,1/λ) ≤ 2^(v s). The initial integer must be odd,
the output after S shortcut steps has no parity restriction.
-/

@[expose] public section

namespace Collatz.IntegerWindow

open Function Filter Topology Finset Rees Matching Fourier GapLaw Precision

noncomputable section

variable {s n h p F : ℕ} {X L A C R ε u v : ℝ}

def FitsInterval (v : ℝ) (s S h p : ℕ) (L : ℝ) : Prop :=
  Fits v s h p ∧ (K h p:ℝ) ≤ radius v s * (L/N S)

def expected (s S h p : ℕ) (L : ℝ) : ℝ :=
  ((S-1).choose (s-1):ℝ) * (L/N S) / K h p

lemma edge (t : Ready ε u v A C s F R) {l : ℝ} (hl : 0 ≤ l)
    (hK : (K h p:ℝ) ≤ radius v s * l) :
    boundary s h p R ≤ 11 * (l * loss A s) := by
  have hr := (zero_lt_one.trans_le t.smooth).le
  have hx : (1:ℝ) ≤ radius v s * l := (Fits.one _ _).trans hK
  have h₁ : 1/(N s:ℝ) ≤ l * loss A s := calc
    _ ≤ radius v s * l / N s := div_le_div_of_nonneg_right hx (N_real _).le
    _ = l * (radius v s / N s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t.shift hl
  have h₂ : (K h p:ℝ)/R ≤ l * loss A s := calc
    _ ≤ radius v s * l / R := div_le_div_of_nonneg_right hK hr
    _ = l * (radius v s / R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t.grid hl
  unfold boundary
  linarith only [h₁,h₂]

theorem relative (t : Ready ε u v A C s F R) (hs : 0 < s) (hn : u*s ≤ n)
    (hk : FitsInterval v s (s+n) h p L) (a b : ℕ) (hx : 0 ≤ X) (hl : 0 < L) :
    |(K h p:ℝ)*(((starts s (s+n) h p a b X L).card:ℝ)/(words s (s+n)).card)
      - L/N (s+n)| ≤ L/N (s+n) * ((C+33)*loss A s) := by
  refine (sum_bound t hs hn hk.1 a b hx hl.le).trans ?_
  have e₁ := edge t (h := h) (p := p) zero_le_one (by rw [mul_one]; exact hk.1)
  rw [one_mul] at e₁
  have ht : 0 ≤ L/N (s+n) := by positivity
  have e₂ := edge t ht hk.2
  linarith only [mul_le_mul_of_nonneg_left e₁ ht,e₂]

lemma words_size (hs : 0 < s) (n : ℕ) :
    (words s (s+n)).card = (s+n-1).choose (s-1) := by
  cases s with
  | zero => omega
  | succ s => rw [Nat.succ_add,cardinal,Nat.succ_sub_one,Nat.succ_sub_one]

lemma rescale {t D r z E : ℝ} (ht : 0 < t) (hD : 0 < D)
    (h : |t*(z/D)-r| ≤ r*E) : |z-D*r/t| ≤ E*(D*r/t) := by
  have hq : 0 < D/t := div_pos hD ht
  have ho := mul_le_mul_of_nonneg_left h hq.le
  rw [← abs_of_pos hq,← abs_mul] at ho
  rw [show D/t*(t*(z/D)-r) = z-D*r/t by field_simp] at ho
  rw [abs_of_pos hq] at ho
  exact ho.trans_eq (by ring)

/-- Counts use the actual shortcut map and its number of odd inputs.
Both endpoint classes, the interval origin and its length can vary. -/
theorem translated (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ S : ℕ, (1+ε)*s ≤ S →
        ∀ h p : ℕ, ∀ X L : ℝ, 0 ≤ X → 0 < L → FitsInterval v s S h p L →
          ∀ a b : ℕ,
          |((starts s S h p a b X L).card:ℝ) - expected s S h p L| ≤
            C * loss A s * expected s S h p L := by
  obtain ⟨u,v,C,hv,hC,hr⟩ := available he ha (SparseMoment.band lines logs)
  refine ⟨v,C+33,hv,by positivity,?_⟩
  filter_upwards [hr,eventually_gt_atTop 0] with s hh hs
  obtain ⟨F,R,t⟩ := hh
  intro S hS
  have hsS : s ≤ S := by
    have h' : (s:ℝ) ≤ S := by nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) s)]
    exact_mod_cast h'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hsS
  have hn : u*s ≤ n := by
    rw [Nat.cast_add] at hS
    linarith [mul_le_mul_of_nonneg_right t.margin.le (Nat.cast_nonneg (α := ℝ) s)]
  intro h p X L hx hl hk a b
  have hD : 0 < ((words s (s+n)).card:ℝ) := by
    exact_mod_cast card_pos.mpr (Matching.inhabited hs (Nat.le_add_right _ n))
  unfold expected
  rw [← words_size hs n]
  exact rescale (K_real _ _) hD (relative t hs hn hk a b hx hl)

end

end Collatz.IntegerWindow
