module

public import Weights.Finite

/-! Exact open-left dyadic cells and the residue arithmetic for their successors. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
namespace Grid

def tv (i : ℕ) : ℝ := (t i:ℝ)
def idx (x : ℝ) := sInf {i | x ≤ tv i}
def inside (i : ℕ) (x : ℝ) := cell i ∧ tv (i-1) < x ∧ x ≤ tv i

variable {i j k r : ℕ} {x : ℝ}

lemma mesh_mono : StrictMono mesh := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold mesh
  by_cases h : n%128 = 127
  · rw [h,show (n+1)%128=0 by omega,show (n+1)/128=n/128+1 by omega,pow_succ]
    have e : 0 < 2^(n/128) := by positivity
    omega
  rw [show (n+1)/128=n/128 by omega]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

lemma tv_mono : StrictMono tv := by
  intro i j h
  simp only [tv,t,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (mesh_mono h)) (by norm_num)

lemma tv_double (i : ℕ) : tv (i+128) = 2*tv i := by
  simp only [tv,t,mesh,show (i+128)%128=i%128 by omega,
    show (i+128)/128=i/128+1 by omega,pow_succ]
  push_cast
  ring

lemma tv_init : tv 0 = 1/4 := by norm_num [tv,t,mesh]
lemma tv_half : tv 1024 = 64 := by norm_num [tv,t,mesh]
lemma tv_last : tv 1152 = 128 := by norm_num [tv,t,mesh]
lemma tv_pos (i : ℕ) : 0 < tv i := by
  apply lt_of_lt_of_le _ (tv_mono.monotone (Nat.zero_le i))
  rw [tv_init]
  norm_num

lemma in_cell (l : 1/4 < x) (u : x ≤ 128) : inside (idx x) x := by
  have h : 1152 ∈ {i | x ≤ tv i} := by change x ≤ tv 1152; rwa [tv_last]
  have hs : x ≤ tv (idx x) := Nat.sInf_mem ⟨1152,h⟩
  have hp : 0 < idx x := tv_mono.lt_iff_lt.mp (tv_init.trans_lt (l.trans_le hs))
  refine ⟨⟨hp,Nat.sInf_le h⟩,lt_of_not_ge fun a => ?_,hs⟩
  have : idx x ≤ idx x - 1 := Nat.sInf_le a
  omega

lemma inside.index (h : inside i x) : idx x = i := by
  have hl := h.1.1
  have hj : x ≤ tv (idx x) := Nat.sInf_mem (s := {j | x ≤ tv j}) ⟨i,h.2.2⟩
  have := tv_mono.lt_iff_lt.mp (h.2.1.trans_le hj)
  exact le_antisymm (Nat.sInf_le h.2.2) (by omega)

lemma inside.halve (h : inside i x) (hi : 128 < i) : inside (i-128) (x/2) := by
  have hu := h.1.2
  have h₁ := tv_double (i-128-1)
  have h₂ := tv_double (i-128)
  rw [show i-128-1+128=i-1 by omega] at h₁
  rw [show i-128+128=i by omega] at h₂
  exact ⟨⟨by omega,by omega⟩,by linarith only [h₁,h.2.1],by linarith only [h₂,h.2.2]⟩

lemma inside.shrink (h : inside i x) (hi : k*128 < i) : inside (i-k*128) (x/2^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.succ_mul] at hi ⊢
    rw [← Nat.sub_sub,pow_succ,← div_div]
    exact (ih (by omega)).halve (by omega)

lemma half_lt (r : ℕ) : half r < modulus := Nat.mod_lt _ (by decide)
lemma half_spec (r : ℕ) : 2*half r ≡ r [MOD modulus] := by
  unfold half
  have e : 2*((r+r%2*modulus)/2) = r+r%2*modulus := by
    rw [show modulus = 1594323 by decide]
    omega
  refine (Nat.ModEq.mul_left 2 (Nat.mod_mod _ _)).trans ?_
  rw [e,add_comm,mul_comm (r%2)]
  exact Nat.ModEq.modulus_mul_add

lemma half_congr {u v : ℕ} (h : u ≡ v [MOD modulus]) : half u = half v := by
  have t := Nat.ModEq.cancel_left_of_coprime (by decide : modulus.gcd 2 = 1)
    ((half_spec u).trans (h.trans (half_spec v).symm))
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (half_lt _)] using t

lemma reduce_unit (r : ℕ) (hr : r%3 ≠ 0) : unit (r%mod12) :=
  ⟨Nat.mod_lt _ (by decide),by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ mod12)]⟩

lemma half_unit (hr : r%3 ≠ 0) : half r % 3 ≠ 0 := by
  have e := Nat.ModEq.of_dvd (by decide : 3 ∣ modulus) (half_spec r)
  unfold Nat.ModEq at e
  omega

lemma many_unit (hr : r%3 ≠ 0) (k : ℕ) : half^[k] r % 3 ≠ 0 := by
  induction k with
  | zero => exact hr
  | succ k ih => rw [iterate_succ_apply']; exact half_unit ih

lemma child_reduce (r : ℕ) : child (r%mod12) true = child r true := by
  apply half_congr
  change 3*(r%mod12)+1 ≡ 3*r+1 [MOD modulus]
  apply Nat.ModEq.add_right
  rw [show modulus=3*mod12 by decide]
  simp [Nat.ModEq, Nat.mul_mod_mul_left]

lemma target_lt (r k : ℕ) : target r k < modulus := by
  cases k with
  | zero => exact half_lt _
  | succ k => rw [target,iterate_succ_apply']; exact half_lt _

lemma target_unit (r k : ℕ) : target r k % 3 ≠ 0 :=
  many_unit (half_unit (by simp [Nat.add_mod])) k

lemma many_reduce (r k : ℕ) : half^[k] (r%mod12) % mod12 = half^[k] r % mod12 := by
  induction k with
  | zero => exact Nat.mod_mod _ _
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have hu (u : ℕ) := Nat.ModEq.of_dvd (by decide : mod12 ∣ modulus) (half_spec u)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : mod12.gcd 2 = 1)
      ((hu _).trans (Nat.ModEq.trans ih (hu _).symm))

end Grid

end
end Collatz.Weights
