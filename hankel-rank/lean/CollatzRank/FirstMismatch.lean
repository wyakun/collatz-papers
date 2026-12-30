module

public import CollatzRank.PowerDivisor
public import CollatzRank.TableTails

/-! A first discrepancy between the formal table and the genuine
one is odd. The integer origin forces the filtered discrepancy to be even. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

theorem filter_step (P : ℤ[X]) (x : ℤ) (o : Bool) (t : ℕ) :
    2*intFilter P (lifted x o) (t+1) =
      3*intFilter P (lifted x o) t + intFilter P (table x o) t := by
  unfold intFilter
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show t+1+i = t+i+1 by omega]
  linear_combination P.coeff i * lifted_step o x (t+i)

theorem filter_discrepancy {P : ℤ[X]} {a : ℕ → ℤ} {b : ℕ → ℚ} {s : ℕ}
    (hb : act (ratPoly P) b = 0)
    (h : ∀ j < s+P.natDegree, b j = a j) :
    (intFilter P a s:ℚ) =
      (P.leadingCoeff:ℚ)*((a (s+P.natDegree):ℚ)-b (s+P.natDegree)) := by
  have he : act (ratPoly P) b s = 0 := congrFun hb s
  rw [act_int_range,Finset.sum_range_succ,← leadingCoeff] at he
  have he' := intFilter_cast P (u := a) (t := s) (y := fun i => (a i:ℚ)) (fun _ _ => rfl)
  rw [he', act_int_range, Finset.sum_range_succ,← leadingCoeff]
  have hm :
      ∑ j ∈ Finset.range P.natDegree, (P.coeff j:ℚ)*(a (s+j):ℚ) =
      ∑ j ∈ Finset.range P.natDegree, (P.coeff j:ℚ)*b (s+j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h _ (Nat.add_lt_add_left (Finset.mem_range.mp hj) s)]
  rw [hm]
  linear_combination he

theorem next_even {P : ℤ[X]} {x : ℤ} {o : Bool} {s : ℕ} {b : ℕ → ℚ}
    (hb : act (ratPoly P) b = 0) (h : ∀ j < s+P.natDegree, b j = table x o j)
    (hs : |intFilter P (lifted x o) 0| < 2^s) :
    ∃ z : ℤ, (2:ℚ)*z = (P.leadingCoeff:ℚ)*
      ((table x o (s+P.natDegree):ℚ)-b (s+P.natDegree)) := by
  have hh (i : ℕ) (hi : i < s) : intFilter P (table x o) i = 0 := by
    have hu := intFilter_cast P (u := table x o) (t := i) (y := b)
      (fun j hj => h (i+j) (by omega))
    rw [hb,Pi.zero_apply] at hu
    exact_mod_cast hu
  have hg := geometric_zero (q := 2) (by decide) (L := s) (a := intFilter P (lifted x o))
    (fun i hi => by
      have he := filter_step P x o i
      rw [hh i hi,add_zero] at he
      exact he) hs s le_rfl
  have ha := filter_step P x o s
  rw [hg,mul_zero,zero_add] at ha
  refine ⟨intFilter P (lifted x o) (s+1),?_⟩
  rw [← filter_discrepancy hb h]
  exact_mod_cast ha

theorem match_odd {a z c l : ℤ} {b : ℚ} (hc : Odd c)
    (ha : a = 0 ∨ a = c) (hb : b = 0 ∨ b = c)
    (hl : l = 1 ∨ l = -1)
    (he : (2:ℚ)*z = (l:ℚ)*((a:ℚ)-b)) : b = a := by
  obtain ⟨b',hb',h'⟩ : ∃ b' : ℤ, b = b' ∧ (b' = 0 ∨ b' = c) := by
    rcases hb with h | h
    · exact ⟨0,by simpa using h,Or.inl rfl⟩
    · exact ⟨c,h,Or.inr rfl⟩
  rw [hb'] at he ⊢
  have h₁ : 2*z = l*(a-b') := by exact_mod_cast he
  obtain ⟨i,hi⟩ := hc
  rcases hl with rfl | rfl <;> exact_mod_cast (show b' = a by omega)

theorem table_match_all {P : ℤ[X]} {x : ℤ} {o : Bool} {n : ℕ} {b : ℕ → ℚ}
    (hb : act (ratPoly P) b = 0) (hf : FormalTable o b)
    (hm : ∀ j < n+P.natDegree, b j = table x o j)
    (hl : P.leadingCoeff = 1 ∨ P.leadingCoeff = -1)
    (hs : |intFilter P (lifted x o) 0| < 2^n) :
    ∀ j, b j = table x o j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < n+P.natDegree
    · exact hm j hj
    let s := j-P.natDegree
    have hsj : s+P.natDegree = j := by dsimp [s]; omega
    have hs' : |intFilter P (lifted x o) 0| < 2^s :=
      hs.trans_le (pow_le_pow_right₀ (by decide) (by omega))
    obtain ⟨z,hz⟩ := next_even hb (fun i hi => ih i (by omega)) hs'
    rw [hsj] at hz
    let c := (if o then 1 else 3 : ℤ)*scale3 x j
    have hc : Odd c := by
      have h₃ : Odd (3:ℤ) := ⟨1,by norm_num⟩
      exact Odd.mul (by split <;> decide) h₃.pow
    have hf' := hf j
    rw [feeding_match ih j le_rfl] at hf'
    apply match_odd hc _ _ hl hz
    · cases o <;> by_cases he : orbit x j % 2 = 0 <;> simp [table,c,he]
    · cases o <;> simpa [c,tableUnit] using hf'

end
end CollatzRank
