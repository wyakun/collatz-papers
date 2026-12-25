module

public import Collatz.Matching.Rectangle

/-!
# An elementary small multiple in the original residue lattice
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

def Brief (S s h p R : ℕ) (i : Index) :=
  ∃ r : ℕ, 0 < r ∧ r ≤ R ∧ Whole (r*freq S s h p i)

/-- The error numerator is signed. Its denominator remains the original K. -/
def Multiple (x : ℝ) (K r : ℕ) (d : ℤ) :=
  ∃ z : ℤ, (r:ℝ)*x = d/(K:ℝ) + z

variable {S s h p R : ℕ} {i : Index}

theorem choose_multiple (hR : 0 < R) (i : Index) :
    ∃ r : ℕ, 0 < r ∧ r ≤ R ∧ ∃ d : ℤ, Multiple (freq S s h p i) (K h p) r d ∧
      |(d:ℝ)/K h p| ≤ 1/(R+1:ℝ) := by
  obtain ⟨r,hr,hu,he⟩ := Real.exists_nat_abs_mul_sub_round_le (freq S s h p i) hR
  let z := round (r*freq S s h p i)
  obtain ⟨n,hn⟩ := freq_lattice S s h p i
  let d := (r:ℤ)*n-(K h p:ℤ)*z
  have e : (d:ℝ)/(K h p) = r*freq S s h p i - z := by
    rw [div_eq_iff (K_real h p).ne']
    unfold d
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,← hn]
    ring
  exact ⟨r,hr,hu,d,⟨z,by rw [e,sub_add_cancel]⟩,by rw [e]; exact he⟩

lemma not_zero {r : ℕ} {d : ℤ} (hr : 0 < r) (hr' : r ≤ R)
    (hl : ¬ Brief S s h p R i) (hm : Multiple (freq S s h p i) (K h p) r d) :
    d ≠ 0 := by
  rintro rfl
  obtain ⟨z,hz⟩ := hm
  exact hl ⟨r,hr,hr',z,by simpa using hz⟩

lemma in_band {d : ℤ} {δ : ℝ} (hu : δ < 1/2)
    (hn : d ≠ 0) (he : |(d:ℝ)/K h p| ≤ δ) : d ∈ band (K h p) := by
  have hk := K_real h p
  rw [abs_div,abs_of_pos hk,div_le_iff₀ hk] at he
  have h₀ : |(d:ℝ)| < K h p := he.trans_lt (mul_lt_of_lt_one_left hk (by linarith))
  rw [band,mem_erase,mem_Ioo]
  exact ⟨hn,by exact_mod_cast abs_lt.mp h₀⟩

end

end Collatz.Matching
