module
public import Crossings.Realization
public import Crossings.Prescription
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

/-! Positive integer windows realizing the deterministic construction in §6.4.
Bit heights use n+1, including at the terminal date. -/
@[expose] public section
noncomputable section
namespace Crossings
open Real Set Filter Function
def bits (x : ℕ) : ℝ := log ((x : ℝ) + 1) / log 2
def gamma : ℝ := log 3 / log 2

theorem gamma_range : 1 < gamma ∧ gamma < 2 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  unfold gamma
  rw [lt_div_iff₀ h, div_lt_iff₀ h, one_mul]
  have l : log 3 < log ((2:ℝ)^2) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow] at l
  exact ⟨log_lt_log (by norm_num) (by norm_num), by norm_num at l; exact l⟩

theorem bit_error {x N : ℕ} (lo : 2^N ≤ x) (hi : x < 2^(N+1))
    (i : ℕ) (le : i ≤ N) :
    let err := bits (step^[i] x) - ((N:ℝ) + ones (word i x) * gamma - i)
    0 ≤ err ∧ err ≤ 2 := by
  obtain ⟨h,g⟩ := uniform_profile lo hi i le
  have l : (3:ℝ)^ones (word i x) * 2^N ≤ 2^i * ((step^[i] x : ℝ)+1) := by exact_mod_cast h
  have u : (2:ℝ)^i * ((step^[i] x : ℝ)+1) ≤ 3^ones (word i x) * 2^(N+2) := by exact_mod_cast g
  have a := log_le_log (by positivity) l
  have b := log_le_log (by positivity) u
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow] at a b
  push_cast at b
  have hp : 0 < log 2 := log_pos (by norm_num)
  dsimp only [bits, gamma]
  constructor <;> field_simp <;> linarith

theorem linear_profile {x l m M : ℕ} (hl : m < l) (lo : 2^(l*M) ≤ x) (hi : x < 2^(l*M+1))
    (count : ∀ j < M, ones (word l (step^[l*j] x)) = m)
    (i : ℕ) (le : i ≤ l*M) :
    |bits (step^[i] x) - ((l:ℝ)*M + (gamma*m/l-1)*i)| ≤ 2*l+2 := by
  obtain ⟨j,r,u,e,hr,hu,hur⟩ := prefix_counts (by omega) count i le
  obtain ⟨h,g⟩ := bit_error lo hi i le
  rw [hu] at h g
  push_cast at h g
  have a : (m:ℝ) < l := by exact_mod_cast hl
  have b : (r:ℝ) < l := by exact_mod_cast hr
  have c : (u:ℝ) ≤ r := by exact_mod_cast hur
  have d : (i:ℝ) = (l:ℝ)*j+r := by exact_mod_cast e
  have t : 0 < (l:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨g1,g2⟩ := gamma_range
  have v : 0 ≤ gamma*m/l := div_nonneg (mul_nonneg (by linarith) (by positivity)) t.le
  have w : gamma*m/l ≤ 2 := (div_le_iff₀ t).mpr (by
    nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have id : gamma*m/l*i = gamma*m*j + (gamma*m/l)*r := by rw [d]; field_simp
  have aux : (u:ℝ)*gamma ≤ 2*l := by nlinarith [Nat.cast_nonneg (α := ℝ) u]
  have aux' : (gamma*m/l)*r ≤ 2*l := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have pos : 0 ≤ (u:ℝ)*gamma := mul_nonneg (by positivity) (by linarith)
  have pos' := mul_nonneg v (Nat.cast_nonneg (α := ℝ) r)
  rw [abs_le, sub_mul, one_mul]
  constructor <;> linarith

/-- The deterministic block formulation of the prescription theorem.
The integers work for all k and all free ultrafilters simultaneously.
The equivalence with the original crossing formulation on smaller open
intervals is discussed separately in the article. -/
theorem integer_prescription {l m : ℕ} (hm : 2 ≤ m) (hl : m < l)
    {F : Set ℝ} (closed : IsClosed F) :
    ∃ x : ℕ → ℕ, (∀ n, 2^(l*4^n) ≤ x n ∧ x n < 2^(l*4^n+1) ∧
      (∀ j < 4^n, word l (step^[l*j] (x n)) = block l m (schedule F n j) ∧
        ones (word l (step^[l*j] (x n))) = m ∧
        (alphabet hm hl).Follows (schedule F n) 1 (fun i => step^[l*i] (x n)) j) ∧
      ∀ i ≤ l*4^n, |bits (step^[i] (x n)) - ((l:ℝ)*4^n + (gamma*m/l-1)*i)| ≤ 2*l+2) ∧
      (∀ U : Filter ℕ, U.NeBot → U ≤ atTop → ∀ a b : ℝ, 0 ≤ a → b ≤ 1 →
        ((∀ k, ∀ᶠ n in U, (alphabet hm hl).Small F a b k n) ↔
          ∀ t ∈ Ioo a b, t ∉ F)) := by
  choose x hx using fun n => realize_schedule hm hl (schedule F n) (4^n)
  refine ⟨x, ?_, fun U _ inf _ _ ha _ => prescribe _ closed U inf ha⟩
  intro n
  obtain ⟨lo,hi,hs⟩ := hx n
  have h (j) (hj : j < 4^n) : ones (word l (step^[l*j] (x n))) = m := by
    rw [(hs j hj).1, block_ones hm hl]
  refine ⟨lo,hi, fun j hj => ⟨(hs j hj).1,h j hj,(hs j hj).2⟩, ?_⟩
  intro i le
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using linear_profile hl lo hi h i le

/-- The prescribed dates are within a bounded distance of the inverse
linear profile. No monotonicity of the actual heights is used. -/
theorem crossing_location {N : ℕ} (f : ℕ → ℝ) {c v E a : ℝ}
    (approx : ∀ i ≤ N, |f i - (c+v*i)| ≤ E)
    (lo : c + E ≤ a) (hi : a < c + v*N - E) (hv : 0 < v) :
    ∃ i < N, IsGreatest {j | j ≤ N ∧ f j ≤ a} i ∧
      |(i:ℝ) - (a-c)/v| ≤ (E+v)/v := by
  classical
  let S := (Finset.range (N+1)).filter fun j => f j ≤ a
  have h0 := (abs_le.mp (approx 0 (Nat.zero_le _))).2
  have nonempty : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simp only [Nat.cast_zero, mul_zero, add_zero] at h0
    linarith
  let i := S.max' nonempty
  have h : IsGreatest {j | j ≤ N ∧ f j ≤ a} i := by
    obtain ⟨j,k⟩ := Finset.mem_filter.mp (S.max'_mem nonempty)
    refine ⟨⟨Nat.le_of_lt_succ (Finset.mem_range.mp j), k⟩, ?_⟩
    intro j hj
    exact S.le_max' j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj.1), hj.2⟩)
  have lt : i < N := by
    have ne : i ≠ N := by
      intro he
      have hh := h.1.2
      rw [he] at hh
      linarith [(abs_le.mp (approx N le_rfl)).1]
    exact lt_of_le_of_ne h.1.1 ne
  have ht : a < f (i+1) := lt_of_not_ge fun he => Nat.not_succ_le_self i (h.2 ⟨lt,he⟩)
  have u := (abs_le.mp (approx (i+1) lt)).2
  push_cast at u
  refine ⟨i,lt,h,?_⟩
  rw [abs_le]
  constructor <;> field_simp <;> linarith [(abs_le.mp (approx i lt.le)).1, h.1.2]

theorem slope_requires_two {m l : ℕ} (hl : m < l) (hv : (l:ℝ) < gamma*m) :
    2 ≤ m := by
  by_contra neg
  rcases (show m = 0 ∨ m = 1 by omega) with h | h
  · rw [h] at hv; simp at hv; exact not_lt_of_ge (Nat.cast_nonneg l) hv
  · have l2 : (2:ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
    rw [h] at hv
    norm_num at hv
    linarith [gamma_range.2]

end Crossings
