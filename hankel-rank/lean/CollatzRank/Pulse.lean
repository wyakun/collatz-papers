module

public import CollatzRank.TwoBlocks
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Squarefree.Basic

/-! Minimal polynomials of the periodic pulses used in the quadratic example. -/

@[expose] public section
namespace CollatzRank.Blocks
open Polynomial
noncomputable section

def cyclePoly (p : ℕ) : ℚ[X] := X^(2*p)-C (3^p)
def common : ℚ[X] := X^2-C 3
def spike (p i : ℕ) : ℚ := if i%2 = 0 then 0 else 3^(i/2)*pulse p (i/2)
def back (c : ℚ) (i : ℕ) : ℚ := if i%2 = 0 then 0 else 3^(i/2)*3*c

variable {P Q : ℚ[X]} {u : ℕ → ℚ} {p : ℕ}

theorem kill_multiple (h : act P u = 0) (hd : P ∣ Q) : act Q u = 0 := by
  obtain ⟨R,rfl⟩ := hd
  rw [mul_comm,act_mul,h,map_zero]

theorem geometric_step (l : ℕ) (c : ℚ) (v : ℕ → ℚ) (i : ℕ) :
    act (X^l-C c) v i = v (l+i) - c * v i := by
  simpa only [pow_zero,one_mul,zero_add] using act_period 0 l c v i

theorem common_dvd (p : ℕ) : common ∣ cyclePoly p := by
  rw [cyclePoly,pow_mul,map_pow]
  exact sub_dvd_pow_sub_pow _ _ _

theorem cycle_monic (hp : 0 < p) : (cyclePoly p).Monic :=
  monic_X_pow_sub_C _ (by omega)

theorem cycle_separable (hp : 0 < p) : (cyclePoly p).Separable :=
  separable_X_pow_sub_C _ (by positivity) (by positivity)

theorem spike_least (hp : 0 < p) : LeastFilter (spike p) (cyclePoly p) := by
  have hk : act (cyclePoly p) (spike p) = 0 := by
    funext i
    rw [cyclePoly,geometric_step,Pi.zero_apply,sub_eq_zero,spike,spike,
      show (2*p+i)%2 = i%2 by omega,show (2*p+i)/2 = p+i/2 by omega]
    have hh : pulse p (p+i/2) = pulse p (i/2) := by
      rw [pulse,pulse,Nat.add_assoc]
      simp
    rw [hh,pow_add]
    split <;> ring
  have hn := (cycle_monic hp).ne_zero
  obtain ⟨P,hP⟩ := least_filter_exists hn hk
  have hd : 2*p ≤ P.natDegree := by
    by_contra! h
    have he : spike p = 0 := by
      apply act_unique hP.nonzero hP.kills
      intro i hi
      rw [spike]
      split
      · rfl
      · have hf : ¬p ∣ i/2+1 := fun hx => by have := Nat.le_of_dvd (by omega) hx; omega
        simp [pulse,hf]
    have hh := congrFun he (2*p-1)
    rw [spike,ite_eq_right (show (2*p-1)%2 ≠ 0 by omega),pulse,
      ite_eq_left (show p ∣ (2*p-1)/2+1 by rw [show (2*p-1)/2+1 = p by omega]),
      Pi.zero_apply] at hh
    exact (by positivity : 0 < (3:ℚ)^((2*p-1)/2)*1).ne' hh
  have he : cyclePoly p ∣ P := by
    have hdeg : (cyclePoly p).natDegree ≤ P.natDegree := by
      rwa [cyclePoly,natDegree_X_pow_sub_C]
    obtain ⟨B,hB⟩ := hP.divides _ hk
    have hb : B ≠ 0 := right_ne_zero_of_mul (hB ▸ hn : P*B ≠ 0)
    have h₀ : B.natDegree = 0 := by
      rw [hB,natDegree_mul hP.nonzero hb] at hdeg
      omega
    have hu : IsUnit B := by
      rw [eq_C_of_natDegree_eq_zero h₀] at hb ⊢
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => hb (by rw [hc,map_zero])))
    rw [hB,mul_comm]
    simpa only [one_mul] using (mul_dvd_mul (hu.dvd : B ∣ 1) (dvd_refl P))
  exact ⟨hn,hk,fun _ h => he.trans (hP.divides _ h)⟩

theorem back_killed (c : ℚ) : act common (back c) = 0 := by
  funext i
  rw [common,geometric_step,Pi.zero_apply,sub_eq_zero,back,back,
    show (2+i)%2 = i%2 by omega,show (2+i)/2 = i/2+1 by omega,pow_succ]
  split <;> ring

theorem channel_eq (p : ℕ) (c : ℚ) :
    channel p c = act (X-C 3) (spike p) + back c := by
  funext i
  have he := geometric_step 1 3 (spike p) i
  rw [pow_one] at he
  rw [Pi.add_apply,he,channel,spike,spike,back]
  by_cases hi : i%2 = 0
  · simp only [hi,show (1+i)%2 ≠ 0 by omega,show (1+i)/2 = i/2 by omega,ite_true,ite_false]
    ring
  · simp only [hi,show (1+i)%2 = 0 by omega,ite_true,ite_false]
    ring

theorem spike_divides (hp : 0 < p) (c : ℚ) (hd : common ∣ Q) (hq : act Q (channel p c) = 0) :
    cyclePoly p ∣ Q := by
  rw [channel_eq,map_add,kill_multiple (back_killed c) hd,add_zero,← act_mul] at hq
  have hcop : IsCoprime (X-C 3) (cyclePoly p) := by
    apply (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot,IsRoot,cyclePoly,eval_sub,eval_X_pow,eval_C]
    exact sub_ne_zero.mpr (pow_lt_pow_right₀ (by norm_num : (1:ℚ) < 3)
      (show p < 2*p by omega)).ne'
  exact hcop.symm.dvd_of_dvd_mul_right ((spike_least hp).divides _ hq)

end
end CollatzRank.Blocks
