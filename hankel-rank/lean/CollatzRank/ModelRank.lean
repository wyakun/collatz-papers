module

public import CollatzRank.Pulse
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The two periods share just one quadratic factor. Positivity on the
even positions ensures that this factor is present after adding the channels. -/

@[expose] public section
namespace CollatzRank.Blocks
open Polynomial
noncomputable section

variable {P Q : ℚ[X]} {u v : ℕ → ℚ} {p : ℕ}

theorem common_irreducible : Irreducible common := by
  have he : common.natDegree = 2 := natDegree_X_pow_sub_C _
  apply (irreducible_iff_roots_eq_zero_of_degree_le_three he.ge (by omega)).mpr
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro r hr
  have hh := isRoot_of_mem_roots hr
  rw [IsRoot,common,eval_sub,eval_X_pow,eval_C,sub_eq_zero] at hh
  have hv := congrArg (padicValRat 3) hh
  have h₃ : padicValRat 3 3 = 1 := by exact_mod_cast padicValRat.self (p := 3) (by decide)
  rw [padicValRat.pow,h₃] at hv
  norm_num at hv
  omega

theorem cycle_dvd {m n : ℕ} (h : m ∣ n) : cyclePoly m ∣ cyclePoly n := by
  obtain ⟨k,rfl⟩ := h
  rw [cyclePoly,cyclePoly,← Nat.mul_assoc,pow_mul (X : ℚ[X]) (2*m) k,
    pow_mul (3:ℚ) m k,map_pow C ((3:ℚ)^m) k]
  exact sub_dvd_pow_sub_pow (X^(2*m) : ℚ[X]) (C ((3:ℚ)^m)) k

theorem model_cycle (p : ℕ) : act (cyclePoly (p*(p+1))) (model p) = 0 := by
  rw [model,map_add,kill_multiple (channel_killed p 1) (cycle_dvd (dvd_mul_right _ _)),
    kill_multiple (channel_killed (p+1) 0) (cycle_dvd (dvd_mul_left _ _)),add_zero]

theorem common_present (hp : 0 < p) (hq : act Q (model p) = 0) : common ∣ Q := by
  by_contra h
  obtain ⟨A,B,hab⟩ := common_irreducible.coprime_iff_not_dvd.mpr h
  let v := act A (model p)
  have hv : act common v = model p := by
    have he : act (A*common+B*Q) (model p) = model p := by
      rw [hab,act,map_one]
      rfl
    rw [act,map_add,LinearMap.add_apply] at he
    change act (A*common) (model p) + act (B*Q) (model p) = _ at he
    rw [act_mul B,hq,map_zero,add_zero,mul_comm,act_mul] at he
    exact he
  have step (i : ℕ) : v (2*(i+1)) = 3*v (2*i)+3^i * count p i := by
    have h₀ := congrFun hv (2*i)
    rw [common,geometric_step,(model_pair p i).1,show 2+2*i = 2*(i+1) by omega] at h₀
    linarith
  have hpos (i : ℕ) : 0 ≤ count p i := by unfold count pulse; split_ifs <;> norm_num
  have hg (i : ℕ) : 3^i*v 0 ≤ v (2*i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [step,pow_succ]
      linarith [mul_nonneg (show (0:ℚ) ≤ 3^i by positivity) (hpos i)]
  have ht (j : ℕ) : 3^(p+j)*v 0 < v (2*(p+j)) := by
    induction j with
    | zero =>
      have h₁ : 0 < count p (p-1) := by
        rw [count,pulse,ite_eq_left (show p ∣ p-1+1 by rw [Nat.sub_add_cancel hp])]
        unfold pulse
        split <;> norm_num
      have he := step (p-1)
      rw [Nat.sub_add_cancel hp] at he
      have h₂ : (3:ℚ)^p = 3^(p-1)*3 := by rw [← pow_succ,Nat.sub_add_cancel hp]
      rw [add_zero,h₂,he]
      linarith [hg (p-1),mul_pos (show (0:ℚ) < 3^(p-1) by positivity) h₁]
    | succ j ih =>
      rw [← Nat.add_assoc,step,pow_succ]
      linarith [mul_nonneg (show (0:ℚ) ≤ 3^(p+j) by positivity) (hpos (p+j))]
  have hv' : act (cyclePoly (p*(p+1))) v = 0 := by
    dsimp [v]
    rw [← act_mul,mul_comm,act_mul,model_cycle,map_zero]
  have he := congrFun hv' 0
  rw [cyclePoly,geometric_step,add_zero,Pi.zero_apply,sub_eq_zero] at he
  have hf := ht (p*p)
  rw [show p+p*p = p*(p+1) by ring,he] at hf
  exact lt_irrefl _ hf

theorem bridge (p : ℕ) : cyclePoly (p+1) - X^2 * cyclePoly p = C (3^p) * common := by
  rw [cyclePoly,cyclePoly,common,show 2*(p+1) = 2*p+2 by ring,pow_add,pow_succ (3:ℚ) p,map_mul]
  ring

theorem common_signal (h₁ : act (cyclePoly p) u = 0)
    (h₂ : act (cyclePoly (p+1)) u = 0) : act common u = 0 := by
  have h : act (cyclePoly (p+1) - X^2 * cyclePoly p) u = 0 := by
    rw [act,map_sub,LinearMap.sub_apply]
    change act (cyclePoly (p+1)) u - act (X^2 * cyclePoly p) u = _
    rw [act_mul,h₁,map_zero,h₂,sub_zero]
  rw [bridge] at h
  exact kill_multiple h (by
    have hu : IsUnit (C (3^p) : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by positivity))
    simpa only [one_mul] using (mul_dvd_mul (hu.dvd : (C (3^p) : ℚ[X]) ∣ 1) (dvd_refl common)))

theorem both_divide (hp : 0 < p) (h : act Q (model p) = 0) :
    cyclePoly p ∣ Q ∧ cyclePoly (p+1) ∣ Q := by
  have hm := common_present hp h
  rw [model,map_add,add_eq_zero_iff_eq_neg] at h
  have h₁ : act (cyclePoly p) (act Q (channel p 1)) = 0 := by
    rw [← act_mul,mul_comm,act_mul,cyclePoly,channel_killed,map_zero]
  have h₂ : act (cyclePoly (p+1)) (act Q (channel p 1)) = 0 := by
    rw [h,map_neg,← act_mul,mul_comm,act_mul,cyclePoly,channel_killed,map_zero,neg_zero]
  have hu := common_signal h₁ h₂
  have hv := hu
  rw [h,map_neg,neg_eq_zero] at hv
  rw [← act_mul] at hu hv
  have hs : common * Q ∣ Q^2 := by rw [sq]; exact mul_dvd_mul_right hm _
  exact ⟨((cycle_separable hp).squarefree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      ((spike_divides hp _ (dvd_mul_right _ _) hu).trans hs),
    ((cycle_separable (Nat.succ_pos p)).squarefree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      ((spike_divides (Nat.succ_pos p) _ (dvd_mul_right _ _) hv).trans hs)⟩

/-- The least annihilator is the product with one copy of X²-3 removed. -/
theorem model_least (hp : 0 < p) :
    ∃ R : ℚ[X], R.Monic ∧ R.natDegree = 4*p ∧
      common * R = cyclePoly p * cyclePoly (p+1) ∧ LeastFilter (model p) R := by
  obtain ⟨B,hB⟩ := common_dvd (p+1)
  have hm : common.Monic := monic_X_pow_sub_C _ (by decide)
  have hb : B.Monic := hm.of_mul_monic_left (hB ▸ cycle_monic (Nat.succ_pos p))
  have hn : B.natDegree = 2*p := by
    have hd : (cyclePoly (p+1)).natDegree = 2*(p+1) := natDegree_X_pow_sub_C _
    rw [hB,natDegree_mul hm.ne_zero hb.ne_zero,common,natDegree_X_pow_sub_C] at hd
    omega
  let R := cyclePoly p * B
  have hR : R.Monic := (cycle_monic hp).mul hb
  refine ⟨R,hR,?_,?_,hR.ne_zero,?_,?_⟩
  · rw [show R = cyclePoly p * B from rfl,natDegree_mul (cycle_monic hp).ne_zero
      hb.ne_zero,hn,cyclePoly,natDegree_X_pow_sub_C]
    omega
  · dsimp [R]
    rw [hB]
    ring
  · have hq : cyclePoly (p+1) ∣ R := by rw [hB]; exact mul_dvd_mul_right (common_dvd p) _
    rw [model,map_add,kill_multiple (channel_killed p 1) (show cyclePoly p ∣ R from dvd_mul_right _ _),
      kill_multiple (channel_killed (p+1) 0) hq,add_zero]
  · intro Q hQ
    obtain ⟨⟨H,rfl⟩,hq⟩ := both_divide hp hQ
    have hu : IsUnit (C (3^p) : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by positivity))
    have hw : cyclePoly (p+1) ∣ common*H := by
      apply hu.dvd_mul_left.mp
      rw [← mul_assoc,← bridge,sub_mul,mul_assoc]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hq _)
    rw [hB] at hw
    exact mul_dvd_mul_left _ ((mul_dvd_mul_iff_left hm.ne_zero).mp hw)

end
end CollatzRank.Blocks
