module

public import Collatz.Rates.Main
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

abbrev R := ℤ_[2]

/-- Equality of the first n binary digits. -/
def Agree (n : ℕ) (x y : R) := toZModPow n x = toZModPow n y

variable {x y z : R} {n m t : ℕ}

@[refl] theorem Agree.refl (n : ℕ) (x : R) : Agree n x x := rfl
@[symm] theorem Agree.symm (h : Agree n x y) : Agree n y x := Eq.symm h
theorem Agree.trans (h : Agree n x y) (g : Agree n y z) : Agree n x z := Eq.trans h g

theorem agree_dvd : Agree n x y ↔ (2:R)^n ∣ x-y := by
  rw [Agree, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow,
    Ideal.mem_span_singleton]
  norm_num

theorem agree_norm : Agree n x y ↔ ‖x-y‖ ≤ (2:ℝ)^(-(n:ℤ)) := by
  rw [agree_dvd]
  simpa only [Nat.cast_ofNat, Ideal.mem_span_singleton] using
    (norm_le_pow_iff_mem_span_pow (x-y) n).symm

lemma Agree.mono (h : Agree n x y) (hm : m ≤ n) : Agree m x y :=
  agree_dvd.mpr (dvd_trans (pow_dvd_pow _ hm) (agree_dvd.mp h))

lemma agree_zero (x y : R) : Agree 0 x y := by simp [agree_dvd]

lemma agree_add (x u : R) (n : ℕ) : Agree n (x+2^n*u) x := by simp [agree_dvd]

lemma agree_shift (x u v : R) (m n : ℕ) :
    Agree (m+n) (x+2^m*u) (x+2^m*v) ↔ Agree n u v := by
  rw [agree_dvd, agree_dvd, add_sub_add_left_eq_sub, ← mul_sub, pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero m (by norm_num : (2:R) ≠ 0))]

lemma Agree.offset (h : Agree n y x) : ∃ u : R, y = x+2^n*u := by
  obtain ⟨u, hu⟩ := agree_dvd.mp h
  exact ⟨u, by rw [← hu]; abel⟩

lemma agree_nat (a b n : ℕ) : Agree n a b ↔ a ≡ b [MOD 2^n] := by
  rw [Agree, map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff]

lemma agree_nat_lt {a b n : ℕ} (ha : a < 2^n) (hb : b < 2^n) :
    Agree n a b ↔ a = b := by
  rw [agree_nat, Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma agree_one (u : R) : Agree 1 u 0 ∨ Agree 1 u 1 := by
  unfold Agree
  rw [map_zero, map_one]
  generalize toZModPow 1 u = b
  change ZMod 2 at b
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma not_agree_one : ¬Agree 1 0 1 := by
  simp [Agree]

lemma agree_unit (u : R) : IsUnit u ↔ Agree 1 u 1 := by
  have h : IsUnit u ↔ ¬ Agree 1 u 0 := by
    rw [agree_dvd, sub_zero, pow_one]
    rw [← not_iff_not, not_not, PadicInt.not_isUnit_iff, norm_lt_one_iff_dvd]
    norm_num
  rw [h]
  exact ⟨fun h' => (agree_one u).resolve_left h',
    fun hu h0 => not_agree_one (h0.symm.trans hu)⟩

lemma Agree.eval (h : Agree n x y) (f : R[X]) : Agree n (f.eval x) (f.eval y) := by
  rw [Agree, ← eval_map_apply, ← eval_map_apply, show toZModPow n x = _ from h]

theorem agree_open (n : ℕ) (x : R) : IsOpen {y | Agree n y x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  apply Filter.mem_of_superset (Metric.ball_mem_nhds y (show 0 < (2:ℝ)^(-(n:ℤ)) by positivity))
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  exact (agree_norm.mpr hz.le).trans hy

theorem agree_closed (n : ℕ) (x : R) : IsClosed {y | Agree n y x} := by
  simp only [agree_norm]
  exact isClosed_le (by fun_prop) continuous_const

/-- A binary subdivision principle for all finite-depth observables. -/
theorem subdivision {G : ℕ → R → Prop}
    (hs : ∀ {n x y}, Agree n x y → G n x → G n y)
    (ha : ∀ n x, G (n+1) x → G (n+1) (x+2^n) → G n x)
    (hl : ∀ x, ∃ n, G n x) : G 0 0 := by
  choose d hd using hl
  obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subcover
    (fun x : R => {y | Agree (d x) y x}) (fun x => agree_open _ x)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Agree.refl _ _⟩)
  let N := s.sup d
  have hv : ∀ i n x, N ≤ i+n → (∀ m, m < n → ¬G m x) → G n x := by
    intro i
    induction i with
    | zero =>
      intro n x hn hh
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (h (Set.mem_univ x))
      obtain ⟨hmem,hxz⟩ := Set.mem_iUnion.mp hz
      have hg := hs (Agree.symm hxz) (hd z)
      have he : d z ≤ N := le_sup hmem
      rcases (show d z ≤ n by omega).eq_or_lt with e|e
      · exact e ▸ hg
      exact False.elim (hh _ e hg)
    | succ i ih =>
      intro n x hn hh
      by_cases hx : G n x
      · exact hx
      apply ha
      · exact ih _ _ (by omega) (fun m hm h => by
          rcases (show m ≤ n by omega).eq_or_lt with e|e
          · exact hx (e ▸ h)
          exact hh _ e h)
      · refine ih _ _ (by omega) ?_
        intro m hm h
        have ht := hs ((show Agree n (x+2^n) x by simpa using agree_add x 1 n).mono
          (show m ≤ n by omega)) h
        rcases (show m ≤ n by omega).eq_or_lt with e|e
        · exact hx (e ▸ ht)
        exact hh _ e ht
  exact hv N 0 0 (by omega) (by simp)

end

end Collatz.Local
