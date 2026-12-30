module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Integer linear filters. Lists are in ascending order and may have trailing zeroes.
The integer symbol for a list of length d+1 is q^d P((q+1)/q).
This file proves that an exceptional root can be removed without raising the norm. -/

@[expose] public section
namespace CollatzRank

def applyAt : List ℤ → (ℕ → ℤ) → ℕ → ℤ
  | [], _, _ => 0
  | v :: vs, a, t => v * a t + applyAt vs a (t+1)

def weight : List ℤ → ℤ
  | [] => 0
  | v :: vs => |v| + weight vs

def ratioSymbol (q r : ℤ) : List ℤ → ℤ
  | [] => 0
  | v :: vs => v * q^vs.length + r * ratioSymbol q r vs

def symbol (q : ℤ) : List ℤ → ℤ
  | [] => 0
  | v :: vs => v * q^vs.length + (q+1) * symbol q vs

theorem ratioSymbol_neighbor (q : ℤ) (p : List ℤ) :
    ratioSymbol q (q+1) p = symbol q p := by
  induction p with
  | nil => rfl
  | cons v vs ih => simp only [symbol, ratioSymbol, ih]

theorem weight_nonneg (vs : List ℤ) : 0 ≤ weight vs := by
  induction vs with
  | nil => simp [weight]
  | cons v vs ih => exact add_nonneg (abs_nonneg v) ih

theorem applyAt_bound {a : ℕ → ℤ} {t : ℕ} {U : ℤ} (vs : List ℤ)
    (ha : ∀ i < vs.length, |a (t+i)| ≤ U) :
    |applyAt vs a t| ≤ weight vs * U := by
  induction vs generalizing t with
  | nil => simp [applyAt, weight]
  | cons v vs ih =>
    have h₀ : |a t| ≤ U := by simpa using ha 0 (by simp)
    have h₁ : |applyAt vs a (t+1)| ≤ weight vs * U :=
      ih (fun i hi => by
        rw [show t+1+i = t+(i+1) by omega]
        exact ha (i+1) (by simpa using hi))
    rw [applyAt, weight, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ h₁)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)

theorem neighbor_coprime (q : ℤ) : IsCoprime q (q+1) := by
  exact ⟨-1, 1, by ring⟩

/-- A finite integral geometric progression cannot start strictly below q^L in modulus. -/
theorem coprime_geometric_zero {q r : ℤ} (hq : 1 ≤ q) (hqr : IsCoprime q r) {L : ℕ} {a : ℕ → ℤ}
    (h : ∀ i < L, q * a (i+1) = r * a i) (h₀ : |a 0| < q^L) :
    ∀ i ≤ L, a i = 0 := by
  have hq' : 0 < q := by omega
  have hh : ∀ i ≤ L, q^i * a i = r^i * a 0 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ, mul_assoc, h i hi]
      linear_combination r * ih (by omega)
  have hdiv : q^L ∣ a 0 := by
    have hc : IsCoprime (q^L) (r^L) := hqr.pow
    exact hc.dvd_of_dvd_mul_left ⟨a L, (hh L le_rfl).symm⟩
  have hz : a 0 = 0 := by
    rcases le_total 0 (a 0) with hsign | hsign
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hsign ((abs_lt.mp h₀).2) hdiv
    · have hneg : -a 0 = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt
        (by omega) (by have := (abs_lt.mp h₀).1; omega) (dvd_neg.mpr hdiv)
      omega
  intro i hi
  have hprod := hh i hi
  rw [hz, mul_zero] at hprod
  exact (mul_eq_zero.mp hprod).resolve_left (by positivity)

/-- A finite integral geometric progression cannot start strictly below q^L in modulus. -/
theorem geometric_zero {q : ℤ} (hq : 1 ≤ q) {L : ℕ} {a : ℕ → ℤ}
    (h : ∀ i < L, q * a (i+1) = (q+1) * a i) (h₀ : |a 0| < q^L) :
    ∀ i ≤ L, a i = 0 := by
  exact coprime_geometric_zero hq (neighbor_coprime q) h h₀

/-- Division by qX-r, in a form recording both directions of the norm estimate.
No restriction on the leading coefficient, so padding is respected. -/
theorem remove_ratio_root {q r : ℤ} (hq : 1 ≤ q) (hqr : IsCoprime q r) (hlt : q < r) {p : List ℤ} (hp : p ≠ [])
    (h : ratioSymbol q r p = 0) :
    ∃ g : List ℤ, g.length + 1 = p.length ∧ weight g ≤ weight p ∧
      weight p ≤ (q+r) * weight g ∧
      ∀ (a : ℕ → ℤ) (t : ℕ),
        applyAt p a t = q*applyAt g a (t+1) - r*applyAt g a t := by
  generalize hn : p.length = n
  induction n generalizing p with
  | zero => simp_all
  | succ n ih =>
   cases p with
   | nil => contradiction
   | cons v vs =>
    cases vs with
    | nil =>
      have hv : v = 0 := by simpa [ratioSymbol] using h
      exact ⟨[], hn, by simp [weight, hv], by simp [weight, hv],
        by simp [applyAt, hv]⟩
    | cons w ws =>
      have hv : r ∣ v := by
        have hc : IsCoprime r (q^(w::ws).length) :=
          hqr.symm.pow_right
        refine hc.dvd_of_dvd_mul_right ⟨-ratioSymbol q r (w::ws), ?_⟩
        rw [ratioSymbol] at h
        linear_combination h
      obtain ⟨c, rfl⟩ := hv
      have hq1 : r ≠ 0 := by omega
      have he : ratioSymbol q r ((w+q*c)::ws) = 0 := by
        apply (mul_eq_zero.mp (show r * ratioSymbol q r ((w+q*c)::ws) = 0 from ?_)).resolve_left hq1
        simp only [ratioSymbol, List.length_cons, pow_succ] at h ⊢
        linear_combination h
      have heq : ((w+q*c)::ws).length = n := by
        simp only [List.length_cons] at hn ⊢
        omega
      obtain ⟨g, hlen, hle, hge, hg⟩ := ih (by simp) he heq
      refine ⟨-c::g, by simp only [List.length_cons] at hlen ⊢; omega,
        ?_, ?_, ?_⟩
      · have htri := abs_add_le w (q*c)
        rw [abs_mul, abs_of_nonneg (show 0 ≤ q by omega)] at htri
        simp only [weight, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ r by omega)] at hle ⊢
        have hgap := mul_le_mul_of_nonneg_right (show q+1 ≤ r by omega) (abs_nonneg c)
        linarith
      · have htri := abs_add_le (w+q*c) (-(q*c))
        rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ q by omega)] at htri
        simp only [weight, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ r by omega)] at hge ⊢
        linarith
      · intro a t
        have hga := hg a (t+1)
        simp only [applyAt] at hga ⊢
        linear_combination hga

/-- Division by qX-(q+1), in a form recording both directions of the norm estimate.
No restriction on the leading coefficient, so padding is respected. -/
theorem remove_symbol_root {q : ℤ} (hq : 1 ≤ q) {p : List ℤ} (hp : p ≠ [])
    (h : symbol q p = 0) :
    ∃ g : List ℤ, g.length + 1 = p.length ∧ weight g ≤ weight p ∧
      weight p ≤ (2*q+1) * weight g ∧
      ∀ (a : ℕ → ℤ) (t : ℕ),
        applyAt p a t = q*applyAt g a (t+1) - (q+1)*applyAt g a t := by
  rw [← ratioSymbol_neighbor] at h
  rw [show 2*q+1 = q+(q+1) by ring]
  exact remove_ratio_root hq (neighbor_coprime q) (by omega) hp h

end CollatzRank
