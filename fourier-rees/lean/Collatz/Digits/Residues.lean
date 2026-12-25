module

public import Collatz.Digits.Exceptions

/-!
# Representatives of modular powers, including negative starting indices
-/

@[expose] public section

namespace Collatz.Digits

open Finset Classical

noncomputable section

variable {δ : ℝ} {e k u : ℕ} (b : ℕ → ℕ)

def inverse (k : ℕ) := 3^(4^(k+1)-1:ℕ)

lemma inverse_spec (k d : ℕ) :
    (3^d * (inverse k)^d : ℕ) ≡ 1 [MOD 4^(k+1)] := by
  have h : (3 * inverse k : ℕ) ≡ 1 [MOD 4^(k+1)] := by
    obtain ⟨z,hz⟩ := period k
    have he : 0 < (4:ℕ)^(k+1) := by positivity
    rw [inverse,← pow_succ',Nat.sub_add_cancel he,hz]
    simp [Nat.ModEq]
  simpa only [mul_pow,one_pow] using h.pow d

def start (k u a d : ℕ) := u * 3^a * (inverse k)^d

theorem start_spec (k u a d : ℕ) :
    (3^d * start k u a d : ℕ) ≡ u * 3^a [MOD 4^(k+1)] := by
  rw [start,mul_left_comm]
  simpa only [mul_one] using (inverse_spec k d).mul_left (u*3^a)

lemma start_odd (hu : Odd u) (k a d : ℕ) : Odd (start k u a d) := by
  have h : Odd (3:ℕ) := by decide
  exact (hu.mul h.pow).mul h.pow.pow

lemma query_add (u z j : ℕ) {i : ℕ} (hi : i ≤ k) :
    ∃ n : ℕ, query (u+4^(k+1)*z) (b i) i j = query u (b i) i j + n := by
  obtain ⟨v,hv⟩ := pow_dvd_pow (4:ℕ) (Nat.succ_le_succ hi)
  refine ⟨v*z*3^(j+b i),?_⟩
  unfold query
  rw [hv]
  push_cast
  field_simp

lemma congruent_hits {v : ℕ} (h : u ≡ v [MOD 4^(k+1)]) (j : ℕ) :
    hits δ u b (k+1) j = hits δ v b (k+1) j := by
  have aux (x : ℕ) : hits δ x b (k+1) j = hits δ (x % 4^(k+1)) b (k+1) j := by
    refine sum_congr rfl (fun i hi => ?_)
    have h' := Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨n,e⟩ := query_add b (x % 4^(k+1)) (x / 4^(k+1)) j h'
    rw [Nat.mod_add_div] at e
    simp only [e,translated]
  exact (aux u).trans ((congrArg (fun t => hits δ t b (k+1) j)
    (show u % 4^(k+1) = v % 4^(k+1) from h)).trans (aux v).symm)

theorem weight_period {P : ℕ} (h : u * 3^P ≡ u [MOD 4^(k+1)]) (j : ℕ) :
    weight δ u b (k+1) (j+P) = weight δ u b (k+1) j := by
  have e : hits δ u b (k+1) (j+P) = hits δ (u*3^P) b (k+1) j := by
    refine sum_congr rfl (fun i _ => ?_)
    have e' : query u (b i) i (j+P) = query (u*3^P) (b i) i j := by
      unfold query
      rw [show j+P+b i=P+(j+b i) by omega,pow_add (3:ℕ) P,mul_assoc]
    simp only [e']
  rw [weight,e,congruent_hits b h,← weight]

end

end Collatz.Digits
