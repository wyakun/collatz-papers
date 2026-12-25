module

public import Collatz.Basic.Accelerated
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Zify

/-!
# Square classes two odd Collatz steps apart

We use exact equations in ℕ and exchange roots in ℤ. All exponents are unbounded.
-/
@[expose] public section

namespace Collatz.Squares

/-- Write x and z with the same square-free part. We need no square-freeness
condition on the common factor d itself. -/
lemma common_part {x z w : ℕ} (hx : 0 < x) (he : x*z = w^2) :
    ∃ d r s : ℕ, x = d*r^2 ∧ z = d*s^2 := by
  let g := x.gcd w
  let r := x/g
  let s := w/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left w hx
  have hr : r * g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x w)
  have hs : s * g = w := Nat.div_mul_cancel (Nat.gcd_dvd_right x w)
  have hc : r.Coprime s := Nat.coprime_div_gcd_div_gcd hg
  have hrp : 0 < r := by
    by_contra! h
    have e : r = 0 := Nat.eq_zero_of_le_zero h
    rw [e, zero_mul] at hr
    omega
  have h : r * z = g * s^2 := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc
      r * z * g = (r*g) * z := by ring
      _ = w^2 := by rw [hr, he]
      _ = g * s^2 * g := by rw [← hs]; ring
  obtain ⟨d, hd⟩ : r ∣ g :=
    (hc.pow_right 2).dvd_of_dvd_mul_right ⟨z, h.symm⟩
  refine ⟨d, r, s, ?_, ?_⟩
  · rw [← hr, hd]; ring
  · apply Nat.eq_of_mul_eq_mul_left hrp
    rw [h, hd]; ring

/-- A positive even solution of the quadratic equation admits a smaller one. -/
private lemma jump_step {A C u v : ℤ} (hA : 2 < A)
    (hC : 0 < C) (hsmall : C < 4*(A-2))
    (hu : 0 < u) (hv : 0 < v) (heu : u % 2 = 0) (hev : v % 2 = 0)
    (huv : u ≤ v) (he : u^2+v^2+C = A*u*v) :
    ∃ w : ℤ, 0 < w ∧ w % 2 = 0 ∧ w < u ∧ w^2+u^2+C = A*w*u := by
  let w := A*u-v
  have hp : w*v = u^2+C := by dsimp [w]; linarith
  have hw : 0 < w := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hv.le
    nlinarith [sq_nonneg u]
  have hmu : (u-w)*(u-v) < 0 := by
    have hb : 4 ≤ u^2 := by nlinarith [show 2 ≤ u by omega]
    have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ A-2 by omega)
    dsimp [w]
    linarith
  have hwu : w < u := by
    by_contra! hn
    exact (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hn) (sub_nonpos.mpr huv))) hmu
  refine ⟨w, hw, ?_, hwu, ?_⟩
  · dsimp [w]
    rw [Int.sub_emod, Int.mul_emod, heu, hev]
    simp
  · dsimp [w]
    linarith

/-- Vieta descent, independent of the Collatz equations. -/
theorem no_even_pair {A C : ℤ} (hA : 2 < A)
    (hC : 0 < C) (hsmall : C < 4*(A-2))
    {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (hem : m % 2 = 0)
    (hen : n % 2 = 0) (he : m^2+n^2+C = A*m*n) : False := by
  suffices h : ∀ k : ℕ, ∀ u v : ℤ, u+v ≤ (k : ℤ) →
      0 < u → 0 < v → u % 2 = 0 → v % 2 = 0 →
      u^2+v^2+C = A*u*v → False from
    h (m+n).toNat m n (by omega) hm hn hem hen he
  intro k
  induction k with
  | zero =>
    intro u v h hu hv
    omega
  | succ k ih =>
    intro u v h hu hv heu hev hEq
    rcases le_total u v with huv|hvu
    · obtain ⟨w, hw, hew, hwu, hwEq⟩ :=
        jump_step hA hC hsmall hu hv heu hev huv hEq
      exact ih w u (by omega) hw hu hew heu hwEq
    · obtain ⟨w, hw, hew, hwv, hwEq⟩ :=
        jump_step hA hC hsmall hv hu hev heu hvu (by linarith)
      exact ih w v (by omega) hw hv hew hev hwEq

private lemma odd_square_eight {a : ℕ} (ha : a % 2 = 1) : a^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases this with h|h|h|h <;> rw [h]

private lemma two_power_three (a : ℕ) :
    2^a % 3 = if a % 2 = 0 then 1 else 2 := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma odd_power_eight {a : ℕ} (ha : 3 ≤ a) : 2^a % 8 = 0 := by
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le ha
  rw [hw, pow_add]
  change (8*2^w) % 8 = 0
  omega

private lemma discr_three {d : ℕ} (hd : d % 2 = 1) (h : d % 3 ≠ 0) :
    jacobiSym (-3) d = if d % 3 = 1 then 1 else -1 := by
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr hd)]
  change jacobiSym (-3) (d % 12) = _
  have : d % 12 = 1 ∨ d % 12 = 5 ∨ d % 12 = 7 ∨ d % 12 = 11 := by omega
  rcases this with he|he|he|he <;> rw [he] <;> split <;>
    first | omega | norm_num

private lemma discr_two {d : ℕ} (hd : d % 2 = 1) :
    jacobiSym 2 d = if d % 8 = 1 ∨ d % 8 = 7 then 1 else -1 := by
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr hd)]
  change jacobiSym 2 (d % 8) = _
  have : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
  rcases this with he|he|he|he <;> rw [he] <;> norm_num

private lemma jacobi_congr {a d : ℕ} (hd : d ∣ 2^a+3) :
    jacobiSym (-3) d = jacobiSym 2 d ^ a := by
  rw [← jacobiSym.pow_left]
  apply jacobiSym.mod_left'
  obtain ⟨r,hr⟩ := hd
  have h : (2:ℤ)^a + 3 = (d:ℤ)*r := by exact_mod_cast hr
  have he : (2:ℤ)^a = -3 + r * d := by linarith
  rw [he, Int.add_mul_emod_self_right]

/-- The exponents have the same parity in any putative solution.
The reciprocity calculation is implemented by the congruence laws for
the Jacobi symbol (moduli 12 and 8). -/
lemma parity_constraint {x y z a b w : ℕ} (hx : x % 2 = 1)
    (hy : y % 2 = 1) (ha : 0 < a)
    (h1 : 2^a * y = 3*x+1) (h2 : 2^b * z = 3*y+1)
    (he : x*z = w^2) : 2 ≤ a ∧ a % 2 = b % 2 := by
  obtain ⟨d,r,s,hr,hs⟩ := common_part (by omega : 0 < x) he
  have hd : d % 2 = 1 ∧ r % 2 = 1 := by
    have h := hx
    rw [hr, Nat.mul_mod, Nat.pow_mod] at h
    by_cases h0 : d % 2 = 0
    · simp [h0] at h
    by_cases h0' : r % 2 = 0
    · simp [h0'] at h
    omega
  have hd8 : x % 8 = d % 8 := by
    rw [hr, Nat.mul_mod, odd_square_eight hd.2, mul_one, Nat.mod_mod]
  have hd3 : d % 3 = if b % 2 = 0 then 1 else 2 := by
    have h : 2^b*z % 3 = 1 := by omega
    rw [hs, Nat.mul_mod, two_power_three, Nat.mul_mod d, Nat.pow_mod] at h
    have ht : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases ht with e|e|e <;> rw [e] at h <;>
      split_ifs at * <;> norm_num at h <;> omega
  have hdiv : d ∣ 2^a + 3 := by
    have hdz : d ∣ z := ⟨s^2, hs⟩
    have hdx : d ∣ x := ⟨r^2, hr⟩
    have h : 2^a * (2^b*z) = 9*x + (2^a + 3) := by
      rw [h2]
      linear_combination 3 * h1
    have h' := Nat.dvd_sub (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right hdz (2^b)) (2^a)) (dvd_mul_of_dvd_right hdx 9)
    rwa [h, Nat.add_sub_cancel_left] at h'
  have ha2 : 2 ≤ a := by
    by_contra! ha'
    have heq : a = 1 := by omega
    rw [heq] at h1 hdiv
    norm_num at h1 hdiv
    have hdpos : 0 < d := by omega
    have hdle : d ≤ 5 := Nat.le_of_dvd (by decide) hdiv
    interval_cases d <;> norm_num at hdiv <;> omega
  refine ⟨ha2, ?_⟩
  have hj := jacobi_congr hdiv
  rw [discr_three hd.1 (by split_ifs at hd3 <;> omega), discr_two hd.1, hd3] at hj
  by_cases hae : a % 2 = 0
  · have hneg : (-1:ℤ)^a = 1 := by
      obtain ⟨k, hk⟩ := Nat.even_iff.mpr hae
      rw [hk, pow_add, ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    split_ifs at hj <;> simp [hneg] at hj <;> omega
  · have hge : 3 ≤ a := by omega
    have ht : (2^a*y) % 8 = 0 := by
      rw [Nat.mul_mod, odd_power_eight hge, zero_mul]
      decide
    have hd5 : d % 8 = 5 := by omega
    have hneg : (-1:ℤ)^a = -1 := by
      obtain ⟨k, hk⟩ := Nat.odd_iff.mpr (show a % 2 = 1 by omega)
      rw [hk, pow_add, pow_mul]
      norm_num
    rw [hd5] at hj
    split_ifs at hj <;> norm_num [hneg] at hj <;> omega

/-- The reduction to a quadratic with a positive even pair of roots. -/
private lemma middle_one {y m q δ : ℤ} (hy : 1 ≤ y)
    (hm : 0 < m) (hme : m % 2 = 0)
    (hd : δ = 1 ∨ δ = 2)
    (he : 3*δ*q^2 = (δ*m^2*y-1)*(3*y+1)) : y = 1 := by
  by_contra hne
  have hy' : 1 < y := by omega
  let n := m - 6*(q - m*y)
  have hn : 0 < n := by
    have hpos : (δ*m*n - 3)*y = 3*δ*(q-m*y)^2+1 := by
      dsimp [n]
      linear_combination -he
    have hd' : 0 < δ := by omega
    have hp : 0 < 3*δ*(q-m*y)^2+1 := by positivity
    by_contra! h
    have hl := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ δ*m by positivity) h
    have hs := mul_nonpos_of_nonpos_of_nonneg (show δ*m*n - 3 ≤ 0 by omega)
      (show 0 ≤ y by omega)
    omega
  have hneven : n % 2 = 0 := by dsimp [n]; omega
  rcases hd with hd|hd <;> subst δ
  · apply no_even_pair (A := 12*y+2) (C := 36*y+12)
      (by omega) (by omega) (by omega) hm hn hme hneven
    dsimp [n]
    linear_combination 12 * he
  · apply no_even_pair (A := 12*y+2) (C := 18*y+6)
      (by omega) (by omega) (by omega) hm hn hme hneven
    dsimp [n]
    linear_combination 6 * he

private lemma binary_decomp (a : ℕ) : 2^a = 2^(a%2) * (2^(a/2))^2 := by
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- The only square product of endpoints two odd steps apart
is the constant triple 1, 1, 1. -/
theorem odd_square_two_steps {x y z a b w : ℕ} (hx : x % 2 = 1)
    (hy : y % 2 = 1) (hz : z % 2 = 1)
    (ha : 0 < a) (hb : 0 < b)
    (h1 : 2^a * y = 3*x+1) (h2 : 2^b * z = 3*y+1)
    (he : x*z = w^2) : x = 1 ∧ y = 1 ∧ z = 1 ∧ a = 2 ∧ b = 2 := by
  obtain ⟨ha2,hab⟩ := parity_constraint hx hy ha h1 h2 he
  let δ := 2^(a%2)
  let m := 2^(a/2)
  let h := 2^(b/2)
  have hd : δ = 1 ∨ δ = 2 := by
    have : a%2 = 0 ∨ a%2 = 1 := by omega
    rcases this with ha0|ha0 <;> simp [δ, ha0]
  have ha' : 2^a = δ*m^2 := binary_decomp a
  have hb' : 2^b = δ*h^2 := by
    simpa only [δ, h, hab] using binary_decomp b
  have hm : 0 < m := by dsimp [m]; positivity
  have hme : m%2 = 0 := by
    have : 1 ≤ a/2 := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le this
    dsimp [m]
    rw [hk, pow_add, pow_one]
    omega
  have ei : (3:ℤ)*δ*((h:ℤ)*w)^2 =
      ((δ:ℤ)*m^2*y-1)*(3*y+1) := by
    have hfirst : (δ:ℤ)*m^2*y = 3*x+1 := by
      rw [ha'] at h1
      exact_mod_cast h1
    have hsecond : (δ:ℤ)*h^2*z = 3*y+1 := by
      rw [hb'] at h2
      exact_mod_cast h2
    have he' : (x:ℤ)*z = (w:ℤ)^2 := by exact_mod_cast he
    rw [hfirst, add_sub_cancel_right, ← hsecond, mul_pow, ← he']
    ring
  have hy1 : (y:ℤ) = 1 := middle_one (by omega) (by exact_mod_cast hm)
    (by omega) (by omega) ei
  have hz1 : z = 1 := by
    have h4 : 2^b*z = 4 := by omega
    have hdv : z ∣ 4 := ⟨2^b, by rw [mul_comm, h4]⟩
    have hzle := Nat.le_of_dvd (by decide : 0 < 4) hdv
    interval_cases z <;> norm_num at *
  rw [hz1, mul_one] at he h2
  have hw : w % 2 = 1 := by
    rw [he, Nat.pow_mod] at hx
    by_contra hn
    rw [show w%2=0 by omega] at hx
    norm_num at hx
  have hx8 : x % 8 = 1 := by rw [he, odd_square_eight hw]
  have hy1' : y = 1 := by omega
  rw [hy1', mul_one] at h1
  have haeq : a = 2 := by
    by_contra hn
    have he8 := odd_power_eight (show 3 ≤ a by omega)
    omega
  have hbeq : b = 2 := by
    by_cases hb3 : 3 ≤ b
    · have he8 := odd_power_eight hb3
      omega
    interval_cases b <;> norm_num at h2
    omega
  rw [haeq] at h1
  norm_num at h1
  exact ⟨by omega, hy1', hz1, haeq, hbeq⟩

/-- The endpoint version stated directly for the accelerated map. -/
theorem square_endpoints_iff {x : ℕ} (hx : Odd x) :
    IsSquare (x * U (U x)) ↔ x = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have ho := Nat.odd_iff.mp hx
    obtain ⟨hy,a,ha,ea⟩ := odd_step ho
    obtain ⟨hz,b,hb,eb⟩ := odd_step hy
    rw [← pow_two] at hw
    exact (odd_square_two_steps ho hy hz ha hb ea eb hw).1
  · rintro rfl
    simp only [U_one, one_mul]
    exact ⟨1, by decide⟩

/-- Three consecutive odd iterates have square product only at the fixed point. -/
theorem square_triple_iff {x : ℕ} (hx : Odd x) :
    IsSquare (x * U x * U (U x)) ↔ x = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have ho := Nat.odd_iff.mp hx
    obtain ⟨hy,a,_,ea⟩ := odd_step ho
    obtain ⟨hz,b,_,eb⟩ := odd_step hy
    have hcop := (step_coprime ea).symm.mul_right (step_coprime eb)
    rw [← pow_two] at hw
    have ht : U x * (x * U (U x)) = w^2 := by rw [← hw]; ring
    obtain ⟨d,r,s,hr,hs⟩ := common_part (by omega : 0 < U x) ht
    have hd := Nat.eq_one_of_dvd_coprimes hcop (show d ∣ U x from ⟨_,hr⟩) ⟨_,hs⟩
    rw [hd, one_mul, pow_two] at hs
    exact (square_endpoints_iff hx).mp ⟨s,hs⟩
  · rintro rfl
    simp only [U_one, one_mul]
    exact ⟨1, by decide⟩

end Collatz.Squares
