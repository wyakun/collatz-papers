module
public import Crossings.Finite.Balance

/-! Finite examples in the introduction. A prefix of length L consisting
of odd steps has an explicit state at every date through its endpoint. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {L N i : ℕ}

theorem odd_prefix (hi : i ≤ L) :
    step^[i] (2^L-1) + 1 = 2^(L-i)*3^i := by
  induction i with
  | zero =>
    simp only [iterate_zero_apply,Nat.sub_zero,pow_zero,mul_one]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  | succ i ih =>
    let n := step^[i] (2^L-1)
    let a := 2^(L-(i+1))*3^i
    have h : n+1 = 2*a := by
      unfold n a
      rw [ih (by omega),show L-i = L-(i+1)+1 by omega,pow_succ',mul_assoc]
    have e := shortcut_step n
    rw [show n%2 = 1 by omega] at e
    simp only [pow_one] at e
    rw [iterate_succ_apply',pow_succ,← mul_assoc]
    change step n+1 = a*3
    omega

theorem odd_prefix_step (hi : i < L) : IsOdd (2^L-1) i := by
  have e := odd_prefix hi.le
  rw [show L-i = L-(i+1)+1 by omega,pow_succ',mul_assoc] at e
  unfold IsOdd
  omega

theorem odd_prefix_height (hi : i ≤ L) :
    levelAt (2^L-1) i = L + (gamma-1)*i := by
  have e : (step^[i] (2^L-1):ℝ) + 1 = 2^(L-i)*3^i := by exact_mod_cast odd_prefix hi
  rw [levelAt,bits,e,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Nat.cast_sub hi,← gamma_log_two,div_eq_iff log_two_pos.ne']
  ring

theorem pow_two_bits (L : ℕ) : bits (2^L-1) = L := by
  simpa [levelAt] using odd_prefix_height (Nat.zero_le L)

theorem all_odd_minimum (L : ℕ) : bitMin (2^L-1) L = L := by
  apply le_antisymm
  · exact (bitMin_le _ (Nat.zero_le L)).trans_eq (pow_two_bits L)
  obtain ⟨i,hi,e⟩ := (bitMin_spec (2^L-1) L).1
  rw [← e]
  change (L:ℝ) ≤ levelAt (2^L-1) i
  rw [odd_prefix_height hi.2]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr gamma_range.1.le) (Nat.cast_nonneg _))

theorem all_odd_endpoint (L : ℕ) : levelAt (2^L-1) L = gamma * (L:ℝ) := by
  rw [odd_prefix_height le_rfl]
  ring

theorem gamma_double : 3 < 2*gamma := by
  have e : Real.log ((2:ℝ)^3) < Real.log ((3:ℝ)^2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow,← gamma_log_two] at e
  norm_num at e
  exact (mul_lt_mul_iff_left₀ log_two_pos).mp (by linarith)

def threeQuarters (N : ℕ) : ℕ := 2^(3*N/4)-1

theorem three_quarters (n : 4 ≤ N) :
    0 < threeQuarters N ∧ endpointHyp (1/4) (threeQuarters N) N := by
  let L := 3*N/4
  have l : L ≤ N := by unfold L; omega
  have a : (N:ℝ) ≤ 2*L := by exact_mod_cast (show N ≤ 2*L by unfold L; omega)
  have b : 4*(L:ℝ) ≤ 3*N := by exact_mod_cast (show 4*L ≤ 3*N by unfold L; omega)
  have tall : 1 < (2:ℕ)^L := one_lt_pow₀ (by decide) (by unfold L; omega)
  refine ⟨show 0 < 2^L-1 by omega,?_,?_⟩
  · rw [threeQuarters,pow_two_bits]
    unfold L at b
    linarith
  · have e : -((N:ℝ)-L) ≤ levelAt (2^L-1) N - levelAt (2^L-1) L :=
      (bits_rates _ l).1
    rw [all_odd_endpoint] at e
    change (1/4:ℝ)*N ≤ levelAt (2^L-1) N
    linarith only [e,a,mul_le_mul_of_nonneg_right gamma_double.le (Nat.cast_nonneg L)]

def smallPrimes : Finset Nat.Primes :=
  {⟨2,Nat.prime_two⟩,⟨3,Nat.prime_three⟩}

theorem small_primes (a b : ℕ) :
    ∃ e : smallPrimes → ℤ, (∏ p : smallPrimes, ((p.val.val:ℕ):ℂ)^e p) =
      (2:ℂ)^a * 3^b := by
  let p₂ : smallPrimes := ⟨⟨2,Nat.prime_two⟩,mem_insert_self _ _⟩
  let p₃ : smallPrimes := ⟨⟨3,Nat.prime_three⟩,mem_insert_of_mem (mem_singleton_self _)⟩
  have ne : p₂ ≠ p₃ := by
    intro h
    have t : (2:ℕ) = 3 := congrArg (fun p : smallPrimes => p.val.val) h
    contradiction
  let e (p : smallPrimes) : ℤ := if p=p₂ then a else if p=p₃ then b else 0
  refine ⟨e,?_⟩
  rw [← prod_subset (s₁:={p₂,p₃}) (subset_univ _) (by
    intro p _ hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    simp [e,hp.1,hp.2])]
  rw [prod_insert (by simpa using ne),prod_singleton]
  have p2 : p₂.val.val = 2 := rfl
  have p3 : p₃.val.val = 3 := rfl
  simp [e,p2,p3,ne.symm]

theorem boundary_test {k : ℕ} {Y : Fin k → ℂ} (l : Fin k) (hi : i ≤ L)
    (eq : Y l = (step^[i] (2^L-1):ℂ)) :
    Bad 1 3 smallPrimes ∅ 0 Y := by
  obtain ⟨e,he⟩ := small_primes (L-i) i
  let T : Test 1 3 smallPrimes (Fin k) := {
    c := fun j => if j=2 then -1 else 1
    exp := fun j => if j=2 then e else 0
    par := fun _ _ => 1
    var := fun j _ => if j=0 then some l else none }
  have val (Z : Fin k → ℂ) : T.value Z = Z l + 1 - 2^(L-i)*3^i := by
    change ∏ p ∈ smallPrimes.attach, ((p.val.val:ℕ):ℂ)^e p = (2:ℂ)^(L-i)*3^i at he
    simp [Test.value,T,Fin.sum_univ_succ,he]
    ring
  refine ⟨T,⟨fun j => ?_,fun _ _ => Or.inl rfl⟩,?_,?_⟩
  · dsimp [T]
    split <;> simp
  · rw [val,eq,sub_eq_zero]
    exact_mod_cast odd_prefix hi
  · exact ⟨fun _ => 2^(L-i)*3^i,by rw [val]; simp⟩


/-- The trajectory in the numerical example, including both endpoints. -/
theorem seven_states :
    (List.range 9).map (fun i => step^[i] 7) = [7,11,17,26,13,20,10,5,8] := by
  decide

theorem seven_example :
    hits 7 5 (31/10) = 0 ∧ hits 7 5 4 = 4 ∧ hits 7 8 (31/10) = 7 ∧
      levelAt 7 8 < 4 := by
  have lo : bits 7 ≤ 31/10 := by
    have e : bits 7 = 3 := by simpa using pow_two_bits 3
    linarith
  have hi : 31/10 < bits 8 := by
    have e := Real.log_lt_log (by norm_num : (0:ℝ) < 2^31)
      (by norm_num : (2:ℝ)^31 < (8+1)^10)
    rw [Real.log_pow,Real.log_pow] at e
    rw [bits,lt_div_iff₀ log_two_pos]
    norm_num at e ⊢
    linarith
  have dt : bits 15 = 4 := by simpa using pow_two_bits 4
  have gt : 4 < bits 20 := by
    rw [← dt,bits,bits]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by norm_num)) log_two_pos
  refine ⟨?_,?_,?_,?_⟩
  · have h : bits (step^[0] 7) ≤ 31/10 := lo
    apply (hits_spec ((bitMin_le 7 (Nat.zero_le 5)).trans h)).unique
    refine ⟨⟨by decide,h⟩,?_⟩
    intro i a
    obtain ⟨l,b⟩ := a
    apply le_of_not_gt
    intro n
    have u : ∀ i : Fin 6, 0 < i.val → 8 ≤ step^[i.val] 7 := by decide
    exact hi.not_ge ((bits_mono (u ⟨i,Nat.lt_succ_of_le l⟩ n)).trans b)
  · have h : bits (step^[4] 7) ≤ 4 :=
      (bits_mono (by decide : step^[4] 7 ≤ 15)).trans_eq dt
    apply (hits_spec ((bitMin_le 7 (by decide : 4 ≤ 5)).trans h)).unique
    refine ⟨⟨by decide,h⟩,?_⟩
    intro i a
    obtain ⟨l,b⟩ := a
    apply le_of_not_gt
    intro n
    have e : i = 5 := by omega
    rw [e,show step^[5] 7 = 20 by decide] at b
    exact gt.not_ge b
  · have h : bits (step^[7] 7) ≤ 31/10 :=
      (bits_mono (by decide : step^[7] 7 ≤ 7)).trans lo
    apply (hits_spec ((bitMin_le 7 (by decide : 7 ≤ 8)).trans h)).unique
    refine ⟨⟨by decide,h⟩,?_⟩
    intro i a
    obtain ⟨l,b⟩ := a
    apply le_of_not_gt
    intro n
    have e : i = 8 := by omega
    rw [e,show step^[8] 7 = 8 by decide] at b
    exact hi.not_ge b
  · rw [levelAt,show step^[8] 7 = 8 by decide,← dt,bits,bits]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by norm_num)) log_two_pos

end Finite
end Crossings
