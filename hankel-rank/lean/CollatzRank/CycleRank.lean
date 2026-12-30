module

public import CollatzRank.Recovery
public import CollatzRank.Deadline
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Consequences on actual cycles. The coprime case uses the number
of even inputs in one least period of the shortcut map. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {x : ℤ} {a p m L : ℕ} {u : ℕ → ℚ} {weighted : Bool}

theorem Recovery.permanent (h : Recovery x u weighted L) :
    ∃ P, LeastFilter u P ∧ P.natDegree = centralRank u L ∧
      (∀ J, 2*P.natDegree ≤ J → centralRank u J = P.natDegree) ∧
      ∀ w, w+P.natDegree ≤ L → ∀ Q : ℚ[X], (∀ i < L-w, act Q u i = 0) ↔ P ∣ Q := by
  obtain ⟨P,_,_,_,hP,he,_⟩ := h
  exact ⟨P,hP,he,fun _ => hP.rank_eq,fun _ hw => hP.permanent hw⟩

open Real in
theorem Recovery.log_period (h : Recovery x u weighted L) :
    ∃ a p, FirstReturn x a p ∧ a < centralRank u L ∧ a+p ≤ 2^centralRank u L ∧
      let m := centralRank u L-a
      log p ≤ 11*√((m:ℝ)*log (2*m)) := by
  obtain ⟨a,p,hp,ha,hs,hb⟩ := h.bound
  refine ⟨a,p,hp,ha,hs,?_⟩
  let m := centralRank u L-a
  have hm : 0 < m := Nat.sub_pos_of_lt ha
  have hw : periodFactor weighted m ≤ m := by unfold periodFactor; split <;> omega
  have he : p ≤ m * orderBound m (cutoff m) :=
    (hb _).trans (Nat.mul_le_mul_right _ hw)
  exact (log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast he :
    (p:ℝ) ≤ (m:ℝ) * orderBound m (cutoff m))).trans (log_deadline hm)

theorem three_power_degree {F : ℚ[X]} {h : ℕ} (hf : F ≠ 0)
    (hd : F ∣ X^p-C (3^h)) : p ∣ h*F.natDegree := by
  let _ := (AdjoinRoot.powerBasis hf).finite
  let r := AdjoinRoot.root F
  have hm : Module.finrank ℚ (AdjoinRoot F) = F.natDegree :=
    (AdjoinRoot.powerBasis hf).finrank
  have hr : r^p = algebraMap ℚ (AdjoinRoot F) (3^h) := by
    have he := AdjoinRoot.mk_eq_zero.mpr hd
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at he
    exact he
  have he : (Algebra.norm ℚ r)^p = (3:ℚ)^(h*F.natDegree) := by
    rw [← map_pow,hr,Algebra.norm_algebraMap,hm,pow_mul]
  have hv := congrArg (padicValRat 3) he
  have h₃ : padicValRat 3 3 = 1 := by
    exact_mod_cast padicValRat.self (p := 3) (by decide)
  rw [padicValRat.pow,padicValRat.pow, h₃,mul_one] at hv
  exact_mod_cast (show (p:ℤ) ∣ ((h*F.natDegree:ℕ):ℤ) from ⟨_,hv.symm⟩)

/-- This holds on every periodic trajectory, independent of any initial
rank test. Once the prefix is sufficiently long the smaller rank can be
replaced by the actual entry time plus the dimension of the tail. -/
theorem weighted_cycle_rank (hx : 0 < x) (h : FirstReturn x a p) (o : Bool) :
    ∃ m : ℕ, 0 < m ∧ m ≤ p ∧ p ∣ cycleEvens x a p * m ∧
      ∀ L, 2*(a+m) ≤ L → tableRank x o L = a+m := by
  let c := (3:ℚ)^cycleEvens x a p
  let f := (X:ℚ[X])^p - C c
  have hf : f ≠ 0 := (monic_X_pow_sub_C c h.pos.ne').ne_zero
  obtain ⟨P,hP⟩ := least_filter_exists (q := X^a*f) (mul_ne_zero (by simp) hf)
    (table_binomial_exact o h.period)
  obtain ⟨ha,F,_,_,hm,hdeg,_⟩ := transient_exact hx (table_reads x o) hP h
  obtain ⟨G,hG,hne,_,hd⟩ := transient_split h.pos (by positivity : c ≠ 0) hP.nonzero
    (hP.divides _ (table_binomial_exact o h.period))
  have he : P.natDegree = a+G.natDegree := by
    calc
      _ = (X^(P.rootMultiplicity 0)*G).natDegree := congrArg natDegree hG
      _ = a+G.natDegree := by rw [natDegree_mul (by simp) hne,natDegree_X_pow,ha]
  have hg : G.natDegree ≤ p := by
    have := natDegree_le_of_dvd hd hf
    simpa only [f,natDegree_X_pow_sub_C] using this
  refine ⟨G.natDegree,by omega,hg,three_power_degree hne hd,?_⟩
  intro L hL
  exact (hP.rank_eq (by omega : 2*P.natDegree ≤ L)).trans he

theorem coprime_cycle_rank (hx : 0 < x) (h : FirstReturn x a p)
    (hc : p.Coprime (cycleEvens x a p)) (o : Bool)
    (hL : 2*(a+p) ≤ L) : tableRank x o L = a+p := by
  obtain ⟨m,hm,hle,hd,hstab⟩ := weighted_cycle_rank hx h o
  have he := hle.antisymm (Nat.le_of_dvd hm (hc.dvd_of_dvd_mul_left hd))
  subst m
  exact hstab L hL

end
end CollatzRank
