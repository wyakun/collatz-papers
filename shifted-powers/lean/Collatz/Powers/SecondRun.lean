module

public import Collatz.Powers.Prefix

/-!
# Changing the shift from one to two

For positive valuation k the first step from m^d - 2 is even. Relative
to m^d - 1 this removes one initial odd input. In even degree the lost odd
step is restored at position d*k+1 and the two paths have a common state
and a common count at time d*k + zeros d. The odd-degree endpoint is an
affine function of the old endpoint. See the second parity law in the
paper on first descent.
-/

@[expose] public section

namespace Collatz.Powers.Second

open Function

variable {d k u j : ℕ}

def start (d k u : ℕ) := (2^k * u)^d - 2

/-- State after the prescribed part of a word. -/
noncomputable def suffix (d k u : ℕ) := T^[d*k + zeros d] (start d k u)

lemma initial_odd (hd : 0 < d) (hu : u%2 = 1) (hu' : 1 < u) :
    start d 0 u = 2^(zeros d) * afterZeros d u - 1 ∧ 0 < afterZeros d u := by
  have h := afterZeros_exact hd hu
  have hh : 1 < u^d := Nat.one_lt_pow hd.ne' hu'
  have hp : afterZeros d u ≠ 0 := by
    intro he
    rw [he,Nat.mul_zero] at h
    omega
  simp only [start,pow_zero,one_mul]
  omega

theorem odd_suffix (hd : 0 < d) (hu : u%2 = 1) (hu' : 1 < u) :
    suffix d 0 u + 1 = 3^(zeros d) * afterZeros d u := by
  obtain ⟨he,hp⟩ := initial_odd hd hu hu'
  rw [suffix,Nat.mul_zero,Nat.zero_add,he,run_ones hp le_rfl]
  simp

lemma initial_even (hd : 0 < d) (hk : 0 < k) (hu : 0 < u) :
    start d k u % 2 = 0 ∧ T (start d k u) = 2^(d*k-1)*u^d-1 := by
  have hdk : 0 < d*k := Nat.mul_pos hd hk
  have hp : 0 < 2^(d*k-1)*u^d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hu)
  have he : start d k u = 2*(2^(d*k-1)*u^d-1) := by
    rw [start,split_power,show d*k = d*k-1+1 by omega,Nat.pow_succ',Nat.mul_assoc]
    rw [show d*k-1+1-1 = d*k-1 by omega]
    omega
  rw [he,T_even]
  omega

lemma initial_ones (hd : 0 < d) (hk : 0 < k) (hu : 0 < u)
    (hj : 0 < j) (hj' : j < d*k) :
    T^[j] (start d k u) % 2 = 1 := by
  rw [← Nat.sub_add_cancel hj,iterate_succ_apply,(initial_even hd hk hu).2]
  exact run_ones_odd (Nat.pow_pos hu) (by omega)

lemma join_identity (hd : 0 < d) (hk : 0 < k) (hu : u%2 = 1) :
    3 * T^[d*k] (start d k u) + 2 = 2^(zeros d) * afterZeros d (3^k*u) := by
  have hp : 0 < u^d := Nat.pow_pos (by omega)
  have hdk : 0 < d*k := Nat.mul_pos hd hk
  have he : T^[d*k] (start d k u) + 1 = 3^(d*k-1)*u^d := by
    conv_lhs => rw [← Nat.sub_add_cancel hdk,iterate_succ_apply,(initial_even hd hk (by omega)).2,
      run_ones hp le_rfl,Nat.sub_self,Nat.pow_zero,Nat.one_mul]
  have hv : (3^k*u)%2 = 1 :=
    Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul (Nat.odd_iff.mpr hu))
  have h := afterZeros_exact hd hv
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm k d,← Nat.sub_add_cancel hdk,
    Nat.pow_succ',Nat.mul_assoc,← he] at h
  omega

lemma join_even (hd : 0 < d) (hk : 0 < k) (hu : u%2 = 1) :
    T^[d*k] (start d k u) % 2 = 0 := by
  have h := join_identity hd hk hu
  have he : 2 ∣ 2^(zeros d)*afterZeros d (3^k*u) :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (zeros_pos d).ne') _
  omega

theorem odd_degree_suffix (ho : d%2 = 1) (hk : 0 < k) (hu : u%2 = 1) :
    3 * suffix d k u + 1 = afterZeros d (3^k*u) := by
  have hd : 0 < d := by omega
  have h := join_identity hd hk hu
  have he := double_T_even (join_even hd hk hu)
  rw [zeros_odd ho,Nat.pow_one] at h
  rw [suffix,zeros_odd ho,iterate_succ_apply']
  omega

lemma even_pair (hd : 0 < d) (he : d%2 = 0) (hk : 0 < k) (hu : u%2 = 1) :
    T^[d*k+1] (start d k u) % 2 = 1 ∧
    T^[d*k+2] (start d k u) = 2^(zeros d-2)*afterZeros d (3^k*u) := by
  have h := join_identity hd hk hu
  have hz : 2 ≤ zeros d := by rw [zeros_even he]; omega
  have hc := double_T_even (join_even hd hk hu)
  rw [show zeros d = 2+(zeros d-2) by omega,Nat.pow_add,Nat.mul_assoc] at h
  norm_num only [Nat.reducePow] at h
  have ho : T^[d*k+1] (start d k u) % 2 = 1 := by
    rw [iterate_succ_apply']
    omega
  refine ⟨ho,?_⟩
  have hb := double_T_odd ho
  rw [iterate_succ_apply'] at hb
  rw [show d*k+2 = (d*k+1)+1 by omega,iterate_succ_apply',iterate_succ_apply']
  omega

theorem even_degree_suffix (hd : 0 < d) (he : d%2 = 0) (hk : 0 < k) (hu : u%2 = 1) :
    suffix d k u = afterZeros d (3^k*u) := by
  have hz : 2 ≤ zeros d := by rw [zeros_even he]; omega
  rw [suffix,show d*k+zeros d = (zeros d-2)+(d*k+2) by omega,
    iterate_add_apply,(even_pair hd he hk hu).2,run_zeros _ le_rfl]
  simp

end Collatz.Powers.Second
