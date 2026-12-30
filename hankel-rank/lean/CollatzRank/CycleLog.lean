module

public import CollatzRank.CycleBands

/-! A height-independent bound for the defect of the cycle multiplier.
The tail degree of each weighted word can be used as the denominator. -/

@[expose] public section
namespace CollatzRank
open Real Finset
noncomputable section

theorem count_split (x : ℤ) (i : ℕ) : oddCount x i + evenCount x i = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [oddCount,evenCount]; split <;> omega

variable {x : ℤ} {a p m : ℕ}

theorem cycle_count (x : ℤ) (a p : ℕ) :
    oddCount (orbit x a) p + cycleEvens x a p = p := by
  have he := count_split x (a+p)
  rw [oddCount_add] at he
  have ha := count_split x a
  have hm := (evenCount_window x a p).1
  unfold cycleEvens
  omega

private theorem log_step (hx : 0 < x) (i : ℕ) :
    let r := log (orbit x (i+1)) + log 2 - log (orbit x i)
      - ((oddCount x (i+1):ℝ) - oddCount x i)*log 3
    0 ≤ r ∧ 3*r ≤ 1/(orbit x i:ℝ) := by
  have hn : (0:ℝ) < orbit x i := by exact_mod_cast orbit_pos hx i
  have hn' : (0:ℝ) < orbit x (i+1) := by exact_mod_cast orbit_pos hx (i+1)
  dsimp only
  rw [← log_mul hn'.ne' (by norm_num),oddCount]
  split
  · rename_i he
    have hh : (orbit x (i+1):ℝ)*2 = orbit x i := by
      exact_mod_cast (show orbit x (i+1)*2 = orbit x i by rw [orbit,ite_eq_left he]; omega)
    simp only [hh, sub_self, zero_mul, mul_zero]
    exact ⟨le_rfl,div_nonneg zero_le_one hn.le⟩
  · rename_i he
    have hh : (orbit x (i+1):ℝ)*2 = 3*orbit x i+1 := by
      exact_mod_cast (show orbit x (i+1)*2 = 3*orbit x i+1 by rw [orbit,ite_eq_right he]; omega)
    rw [hh, Nat.cast_succ,add_sub_cancel_left,one_mul,← sub_add_eq_sub_sub,← log_mul hn.ne' (by norm_num),
      mul_comm (orbit x i:ℝ),← log_div (by positivity) (by positivity)]
    constructor
    · exact log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
    · apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by norm_num :
        (0:ℝ) ≤ 3)).trans
      apply le_of_eq
      field_simp
      ring

theorem log_correction (hx : 0 < x) (N : ℕ) :
    let r := N*log 2 - (oddCount x N:ℝ)*log 3 + log (orbit x N) - log x
    0 ≤ r ∧ 3*r ≤ ∑ i ∈ range N, 1/(orbit x i:ℝ) := by
  induction N with
  | zero => simp [orbit,oddCount]
  | succ i ih =>
    have hh := log_step hx i
    dsimp only at ih hh ⊢
    rw [Nat.cast_succ,sum_range_succ]
    constructor <;> linarith [ih.1,ih.2,hh.1,hh.2]

theorem FirstReturn.log_defect (h : FirstReturn x a p) (hx : 0 < x) :
    let u := oddCount (orbit x a) p
    0 < (p:ℝ)*log 2 - u*log 3 ∧ (p:ℝ)*log 2 - u*log 3 ≤ 40 := by
  have hy := orbit_pos hx a
  have h₀ := log_correction hy p
  have hr := reciprocal_sum_bound hy h.distinct_path h.on_cycle
  have he : orbit (orbit x a) p = orbit x a := by rw [← orbit_add]; exact h.period 0
  dsimp only at h₀ ⊢
  rw [he,add_sub_cancel_right] at h₀
  refine ⟨lt_of_le_of_ne h₀.1 ?_,by linarith [h₀.2]⟩
  intro hz
  have heq := sub_eq_zero.mp hz.symm
  rw [← log_pow,← log_pow] at heq
  have hv := congrArg Real.exp heq
  rw [Real.exp_log (by positivity),Real.exp_log (by positivity)] at hv
  have hd : (2:ℕ)^p = 3^oddCount (orbit x a) p := by exact_mod_cast hv
  have ho : Odd (3^oddCount (orbit x a) p : ℕ) := (by decide : Odd (3:ℕ)).pow
  have hh : Even (2^p : ℕ) := even_two.pow_of_ne_zero h.pos.ne'
  rw [hd] at hh
  exact (Nat.not_even_iff_odd.mpr ho) hh

theorem weighted_log_gap (hx : 0 < x) (h : FirstReturn x a p)
    (hm : 0 < m) (hd : p ∣ cycleEvens x a p * m) :
    ∃ j : ℕ, j ≤ m ∧ p*j = oddCount (orbit x a) p*m ∧
      0 < (m:ℝ)*log 2 - j*log 3 ∧ p*((m:ℝ)*log 2 - j*log 3) ≤ 40*m := by
  let u := oddCount (orbit x a) p
  have hu : u + cycleEvens x a p = p := cycle_count x a p
  have ht : p ∣ u*m := by
    have h₀ : p ∣ u*m + cycleEvens x a p*m := by rw [← add_mul,hu]; exact dvd_mul_right _ _
    simpa using Nat.dvd_sub h₀ hd
  obtain ⟨j,hj⟩ := ht
  refine ⟨j,?_,hj.symm,?_⟩
  · exact le_of_mul_le_mul_left (hj ▸ Nat.mul_le_mul_right m (show u ≤ p by omega)) h.pos
  have he : (u:ℝ)*m = p*j := by exact_mod_cast hj
  have he' : (p:ℝ)*((m:ℝ)*log 2-j*log 3) = (p*log 2-u*log 3)*(m:ℝ) := by
    rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc (p:ℝ) (j:ℝ),← he]
    ring
  obtain ⟨hp,hb⟩ := h.log_defect hx
  constructor
  · apply pos_of_mul_pos_right _ (Nat.cast_nonneg p)
    rw [he']
    exact mul_pos hp (by positivity)
  · rw [he']
    exact mul_le_mul_of_nonneg_right hb (by positivity)

end
end CollatzRank
