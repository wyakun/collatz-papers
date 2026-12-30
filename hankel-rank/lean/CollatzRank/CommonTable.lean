module

public import CollatzRank.TableCompare
public import CollatzRank.CycleLog
public import CollatzRank.PeriodTest

/-! Once an orbit is periodic both weighted words have exactly the
same annihilators. Neither of the two excluded eigenvalues is possible. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {x : ℤ} {a p : ℕ}

theorem even_run {y : ℤ} (j : ℕ) (hj : oddCount y j = 0) :
    2^j * orbit y j = y := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [oddCount] at hj
    split at hj
    · rename_i he
      rw [pow_succ,mul_assoc,orbit,ite_eq_left he,show 2*(orbit y j/2) = orbit y j by omega]
      exact ih hj
    · omega

theorem FirstReturn.even_range (h : FirstReturn x a p) (hx : 0 < x) :
    0 < cycleEvens x a p ∧ cycleEvens x a p < p := by
  have he := cycle_count x a p
  have ha := orbit_pos hx a
  constructor
  · by_contra! hz
    have hu : oddCount (orbit x a) p = p := by omega
    have hl := (h.log_defect hx).1
    rw [hu] at hl
    have h₀ : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h₀.le (Nat.cast_nonneg (α := ℝ) p)]
  · by_contra! hz
    have hv := even_run (y := orbit x a) p (by omega)
    rw [← orbit_add,show orbit x (a+p) = orbit x a from h.period 0] at hv
    have ht : (1:ℤ) < 2^p := one_lt_pow₀ (by norm_num) h.pos.ne'
    nlinarith [mul_lt_mul_of_pos_right ht ha]

theorem power_binomial (h : PeriodFrom x a p) :
    act (X^a*(X^p-C (3^cycleEvens x a p))) (powerWord x) = 0 := by
  have he : powerWord x =
      (fun i => (table x true i:ℚ)) + (1/3:ℚ) • (fun i => (table x false i:ℚ)) := by
    funext i
    simp only [powerWord,table,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ite_true,
      Bool.false_eq_true,ite_false]
    split <;> push_cast <;> ring
  rw [he,map_add,map_smul,table_binomial_exact true h,table_binomial_exact false h,
    smul_zero,add_zero]

theorem power_filter_iff (hx : 0 < x) (h : FirstReturn x a p) (o : Bool) (Q : ℚ[X]) :
    act Q (powerWord x) = 0 ↔ act Q (fun i => (table x o i:ℚ)) = 0 := by
  have hh := mode_filter x o Q
  have hm : IsCoprime (mode o) (X^a*(X^p-C (3^cycleEvens x a p))) := by
    apply (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot,IsRoot,eval_mul,eval_sub,eval_X_pow,eval_C,eval_X_pow]
    apply mul_ne_zero (pow_ne_zero _ (by cases o <;> norm_num [tableBase]))
    obtain ⟨h₀,hl⟩ := h.even_range hx
    cases o
    · rw [show tableBase false = 1 from rfl,one_pow]
      exact sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : (1:ℚ) < 3) h₀.ne').ne
    · exact sub_ne_zero.mpr (pow_lt_pow_right₀ (by norm_num : (1:ℚ) < 3) hl).ne'
  constructor
  · intro hq
    rw [act_mul,hq,map_zero] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_left (tableChange_ne _)
  · intro hq
    rw [hq,smul_zero] at hh
    have hn : (X:ℚ[X])^a*(X^p-C ((3:ℚ)^cycleEvens x a p)) ≠ 0 :=
      mul_ne_zero (by simp) (monic_X_pow_sub_C _ h.pos.ne').ne_zero
    obtain ⟨P,hP⟩ := least_filter_exists hn (power_binomial h.period)
    have hc := hm.symm.of_isCoprime_of_dvd_left (hP.divides _ (power_binomial h.period))
    exact hP.multiple (hc.dvd_of_dvd_mul_left (hP.divides _ hh))

theorem common_table_filter (hx : 0 < x) (h : FirstReturn x a p)
    (P : ℚ[X]) (o : Bool) :
    LeastFilter (powerWord x) P ↔ LeastFilter (fun i => (table x o i:ℚ)) P := by
  have hs := power_filter_iff hx h o
  constructor
  · intro hp
    exact ⟨hp.nonzero,(hs P).mp hp.kills,fun Q he => hp.divides _ ((hs Q).mpr he)⟩
  · intro hp
    exact ⟨hp.nonzero,(hs P).mpr hp.kills,fun Q he => hp.divides _ ((hs Q).mp he)⟩

theorem common_table_degree (hx : 0 < x) (h : FirstReturn x a p) :
    ∃ (P F : ℚ[X]) (m : ℕ), 0 < m ∧ m ≤ p ∧ p ∣ cycleEvens x a p * m ∧
      P.Monic ∧ a = P.rootMultiplicity 0 ∧ P = X^a*F ∧ F.natDegree = m ∧
      P.natDegree = a+m ∧ LeastFilter (powerWord x) P ∧
      ∀ o : Bool, LeastFilter (fun i => (table x o i:ℚ)) P ∧
        ∀ L, 2*(a+m) ≤ L → tableRank x o L = a+m := by
  obtain ⟨m,hm,hle,hd,hs⟩ := weighted_cycle_rank hx h true
  have hn : (X:ℚ[X])^a*(X^p-C ((3:ℚ)^cycleEvens x a p)) ≠ 0 :=
    mul_ne_zero (by simp) (monic_X_pow_sub_C _ h.pos.ne').ne_zero
  obtain ⟨Q,hQ⟩ := least_filter_exists hn (power_binomial h.period)
  obtain ⟨P,hmon,hP,_⟩ := hQ.normalize
  have ho (o : Bool) := (common_table_filter hx h P o).mp hP
  let L := 2*(a+m+P.natDegree)
  have he : P.natDegree = a+m :=
    ((ho true).rank_eq (L := L) (by dsimp [L]; omega)).symm.trans (hs L (by dsimp [L]; omega))
  obtain ⟨ha,F,_,hf,_,hdeg,_,_⟩ := transient_exact hx (table_reads x true) (ho true) h
  refine ⟨P,F,m,hm,hle,hd,hmon,ha,hf,by omega,he,hP,fun o => ⟨ho o,fun J hJ => ?_⟩⟩
  exact ((ho o).rank_eq (L := J) (by omega)).trans he

/-- Starting with one finite rank test, recover the rank of both words
at that very length and the small linear form at the recovered degree. -/
theorem table_rank_gap {N d : ℕ} (o : Bool) (hx : 0 < x)
    (hr : tableRank x o N ≤ d) (hN : quadLength d ≤ N) (hs : (x+1)*5^d < 2^(N-d)) :
    let k := tableRank x o N
    ∃ a p, FirstReturn x a p ∧ a < k ∧ a+p ≤ 2^k ∧ (∀ u, tableRank x u N = k) ∧
      let m := k-a
      0 < m ∧ m ≤ p ∧ p ∣ cycleEvens x a p * m ∧
      ∃ j : ℕ, j ≤ m ∧ p*j = (p-cycleEvens x a p)*m ∧
        0 < (m:ℝ)*Real.log 2 - j*Real.log 3 ∧
        p*((m:ℝ)*Real.log 2 - j*Real.log 3) ≤ 40*m := by
  obtain ⟨P,a,p,_,hP,hk,hf,_,ha,hb,_⟩ := table_recovery o hx hr hN hs
  obtain ⟨Q,_,m,hm,hle,hd,_,_,_,_,hdeg,_,hall⟩ := common_table_degree hx hf
  have hQ := (hall o).1
  have he : P.natDegree = Q.natDegree :=
    (natDegree_le_of_dvd (hP.divides _ hQ.kills) hQ.nonzero).antisymm
      (natDegree_le_of_dvd (hQ.divides _ hP.kills) hP.nonzero)
  change P.natDegree = tableRank x o N at hk
  have hlen := (quad_twice _).trans ((quad_mono hr).trans hN)
  obtain ⟨j,hj,hj',hl,hu⟩ := weighted_log_gap hx hf hm hd
  rw [show oddCount (orbit x a) p = p-cycleEvens x a p by
    have := cycle_count x a p; omega] at hj'
  dsimp only
  rw [← hk,he,hdeg]
  rw [he,hdeg] at ha hb
  refine ⟨a,p,hf,ha,hb,fun u => (hall u).2 N (by omega),?_⟩
  rw [Nat.add_sub_cancel_left]
  exact ⟨hm,hle,hd,j,hj,hj',hl,hu⟩

end
end CollatzRank
