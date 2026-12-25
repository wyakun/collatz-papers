module

public import Collatz.Subspace.Bound
public import Collatz.Subspace.Grid

/-!
# Separating two frequencies from the integer carries

The growth of the inverse modulus can exceed the entire starting
modulus. That case is elementary and has no height condition.
Otherwise the finite inequality has a single external input.
-/

@[expose] public section

namespace Collatz.Subspace

namespace Grid

variable (g : Grid)

def growth : ℕ → ℤ
  | 0 => 1
  | j+1 => growth j * g.gain j

lemma growth_pos (j : ℕ) : 0 < g.growth j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih => rw [growth]; exact mul_pos ih (g.pos j)

lemma inverse_modulus (j : ℕ) : g.C j = g.C 0 * g.growth j := by
  induction j with
  | zero => rw [growth,mul_one]
  | succ j ih => rw [g.inc,ih,growth,mul_assoc]

theorem growth_powers (b c : ℤ) (h : b = 2 ∧ c = 3 ∨ b = 3 ∧ c = 2)
    (M E : ℕ → ℕ) (hm : Antitone M) (he : Monotone E) (j : ℕ) :
    (ofPowers b c h M E hm he).growth j = c^(E j-E 0) := by
  let t := ofPowers b c h M E hm he
  have hp : 0 < c^(E 0) := (t.powers 0 0).pos.2
  apply mul_left_cancel₀ hp.ne'
  rw [← pow_add,Nat.add_sub_of_le (he (Nat.zero_le j))]
  exact (t.inverse_modulus j).symm

variable {g} {k k' : ℤ} {n : ℕ}

def Same (g : Grid) (n : ℕ) (k k' : ℤ) :=
  ∀ j, j < n → g.carry k j = g.carry k' j

theorem Same.propagate (h : g.Same n k k') :
    g.num k 0 - g.num k' 0 = g.growth n * (g.num k n - g.num k' n) := by
  induction n with
  | zero => rw [growth,one_mul]
  | succ n ih =>
    have h₁ := g.carry_eq k n
    rw [h n (Nat.lt_succ_self _),g.carry_eq] at h₁
    have he : g.num k n - g.num k' n =
        g.gain n * (g.num k (n+1) - g.num k' (n+1)) := by linarith only [h₁]
    rw [ih (fun j hj => h _ (by omega)),he,growth,mul_assoc]

/-- The difference at the last cut is an integer Z satisfying both
the real size bound and the congruence of the first cut. -/
theorem Same.certificate (h : g.Same n k k') :
    ∃ Z : ℤ, g.growth n * |Z| < g.A 0 ∧ g.A 0 ∣ g.C n * Z + (k'-k) := by
  refine ⟨g.num k n - g.num k' n,?_,?_⟩
  · rw [← abs_of_pos (g.growth_pos n),← abs_mul,← h.propagate]
    exact numerator_spread (g.powers 0 0) _ _
  rw [g.inverse_modulus n,mul_assoc,← h.propagate,mul_sub]
  have hd (a : ℤ) : g.A 0 ∣ a - g.C 0 * g.num a 0 := (numerator_mod (g.powers 0 0) a).dvd
  have he := dvd_sub (hd k') (hd k)
  convert he using 1
  ring

theorem sparse {g : Grid} (h : g.Same n k k') (hd : |k'-k| < g.A 0)
    (hg : g.A 0 < g.growth n) : k = k' := by
  obtain ⟨Z,hz,ht⟩ := h.certificate
  have h0 : Z = 0 := by
    by_contra hn
    have hp : 1 ≤ |Z| := by rw [abs_eq_max_neg]; omega
    have := le_mul_of_one_le_right (g.growth_pos n).le hp
    omega
  rw [h0,mul_zero,zero_add] at ht
  exact (sub_eq_zero.mp (multiple_vanish ht hd)).symm

end Grid

/-- One threshold for every path and both choices of the bases.
Here A is the initial modulus, C the final inverse modulus, and R
its growth over the observed segment. -/
theorem frequency_separation (ext : External.Schlickewei23) {r : ℕ} (hr : 0 < r) :
    ∃ T : ℤ, 0 < T ∧ ∀ (g : Grid) (n : ℕ) (k k' : ℤ), g.Same n k k' →
      T * |k'-k| < g.A 0 → |k'-k| < g.C n →
      (2 * |k'-k|)^r * (2*g.A 0*g.C n) ≤ g.growth n ^ r → k = k' := by
  obtain ⟨T,hT,h⟩ := uniform ext hr
  refine ⟨T,hT,?_⟩
  intro g n k k' hs hd he hh
  obtain ⟨_,hz,ht⟩ := hs.certificate
  exact (sub_eq_zero.mp
    (h.frequency hT (g.powers 0 n) (g.growth_pos _) hz.le hd he hh ht)).symm

/-- The compact-range criterion in powers of a single scale P.
One may use 2^(floor(σ s / 4)) and then choose r from the linear
height bound. The threshold is independent of the segment. -/
theorem frequency_scale (ext : External.Schlickewei23) {r : ℕ} (hr : 0 < r) :
    ∃ T : ℤ, 0 < T ∧ ∀ (P : ℤ), T < P →
    ∀ (g : Grid) (n : ℕ) (k k' : ℤ), g.Same n k k' →
      |k'-k| ≤ P → P^2 ≤ g.A 0 → P^3 ≤ g.growth n →
      2*g.A 0*g.C n ≤ P^r → k = k' := by
  obtain ⟨T,hT,ht⟩ := frequency_separation ext hr
  refine ⟨T,hT,?_⟩
  intro P hp g n k k' hs hd ha hg hh
  have hp' : 2 ≤ P := by omega
  have pp : 0 < P := by omega
  have hac := (g.powers 0 n).pos
  have hc : g.growth n ≤ g.C n := by
    have h0 := (g.powers 0 0).pos.2
    conv_rhs => rw [g.inverse_modulus n]
    exact le_mul_of_one_le_left (g.growth_pos n).le (by omega)
  have h₁ : P < P^2 := by
    rw [sq]
    nlinarith only [mul_lt_mul_of_pos_left (show 1 < P by omega) pp]
  have h₂ : 2*P^2 ≤ P^3 := by
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right hp' (sq_nonneg P)]
  refine ht g n k k' hs ?_ (by omega) ?_
  · calc
      _ ≤ T*P := mul_le_mul_of_nonneg_left hd hT.le
      _ < P*P := mul_lt_mul_of_pos_right hp pp
      _ ≤ _ := by rwa [← sq]
  calc
    _ ≤ (2 * |k'-k|)^r * P^r := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (2 * |k'-k| * P)^r := (mul_pow _ _ _).symm
    _ ≤ g.growth n ^ r := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right hd pp.le,h₂,hg]

end Collatz.Subspace
