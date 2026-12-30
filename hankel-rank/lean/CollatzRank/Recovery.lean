module

public import CollatzRank.FirstReturn
public import CollatzRank.Stability
public import CollatzRank.OrderBound

/-! Recover the first return from a stable recurrence. For the weighted
tables a period is a repetition up to a nonzero scale. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {x : ℤ} {u : ℕ → ℚ} {P F : ℚ[X]} {a p d L : ℕ} {weighted : Bool}

def ValidScale (weighted : Bool) (c : ℚ) : Prop :=
  c ≠ 0 ∧ (weighted = false → c = 1)

def ReadsPeriods (x : ℤ) (u : ℕ → ℚ) (weighted : Bool) : Prop :=
  ∀ a p, 0 < p → (PeriodFrom x a p ↔
    ∃ c, ValidScale weighted c ∧ act (X^a*(X^p-C c)) u = 0)

theorem states_read (x : ℤ) : ReadsPeriods x (fun i => (orbit x i:ℚ)) false := by
  refine fun _ _ _ => ⟨fun h => ⟨1,⟨one_ne_zero,fun _ => rfl⟩,state_binomial h⟩,?_⟩
  rintro ⟨c,hc,h⟩
  rw [hc.2 rfl] at h
  exact period_of_states h

theorem table_reads (x : ℤ) (o : Bool) :
    ReadsPeriods x (fun i => (table x o i:ℚ)) true := by
  intro a p _
  constructor
  · intro h
    obtain ⟨c,hc,he⟩ := table_binomial o h
    exact ⟨c,⟨hc,by simp⟩,he⟩
  · rintro ⟨c,hc,he⟩
    exact period_of_table hc.1 he

/-- Separate the transient part of a divisor of an eventually geometric relation. -/
theorem transient_split {c : ℚ} (hp : 0 < p) (hc : c ≠ 0) (hn : P ≠ 0)
    (h : P ∣ X^a*(X^p-C c)) :
    ∃ F, P = X^(P.rootMultiplicity 0)*F ∧ F ≠ 0 ∧
      P.rootMultiplicity 0 ≤ a ∧ F ∣ X^p-C c := by
  obtain ⟨F,he,hf⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 0
  simp only [map_zero,sub_zero] at he hf
  have hzero : IsCoprime (X : ℚ[X]) (X^p-C c) := by
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rw [X_dvd_iff,coeff_sub,coeff_X_pow,coeff_C_zero]
    rw [ite_eq_right (by omega),zero_sub]
    exact neg_ne_zero.mpr hc
  have hF : IsCoprime (X : ℚ[X]) F := irreducible_X.coprime_iff_not_dvd.mpr hf
  have hν : X^(P.rootMultiplicity 0) ∣ (X:ℚ[X])^a :=
    hzero.pow_left.dvd_of_dvd_mul_right ((show X^(P.rootMultiplicity 0) ∣ P
      from ⟨F,he⟩).trans h)
  have hdeg := natDegree_le_of_dvd hν (by simp)
  rw [natDegree_X_pow,natDegree_X_pow] at hdeg
  exact ⟨F,he,by intro h'; rw [h',mul_zero] at he; contradiction,hdeg,
    hF.symm.pow_right.dvd_of_dvd_mul_left ((show F ∣ P by rw [he]; exact dvd_mul_left _ _).trans h)⟩

theorem LeastFilter.multiple (hP : LeastFilter u P) (h : P ∣ F) : act F u = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [mul_comm,act_mul,hP.kills,map_zero]

/-- The zero-root multiplicity is exactly the least preperiod. -/
theorem transient_exact (hx : 0 < x) (hr : ReadsPeriods x u weighted)
    (hP : LeastFilter u P) (h : FirstReturn x a p) :
    a = P.rootMultiplicity 0 ∧
      ∃ (F : ℚ[X]) (c : ℚ), P = X^a*F ∧ 0 < F.natDegree ∧
        a + F.natDegree = P.natDegree ∧ ValidScale weighted c ∧ F ∣ X^p-C c := by
  obtain ⟨c,hc,hkill⟩ := (hr a p h.pos).mp h.period
  obtain ⟨F,hf,hne,hν,hdiv⟩ := transient_split h.pos hc.1 hP.nonzero (hP.divides _ hkill)
  have hv : PeriodFrom x (P.rootMultiplicity 0) p :=
    (hr _ _ h.pos).mpr ⟨c,hc,hP.multiple (by
      conv_lhs => rw [hf]
      exact mul_dvd_mul_left _ hdiv)⟩
  have ha := (h.least _ _ h.pos hv).1.antisymm hν
  rw [← ha] at hf
  have hdeg : a + F.natDegree = P.natDegree := by
    rw [hf,natDegree_mul (by simp) hne,natDegree_X_pow]
  refine ⟨ha,F,c,hf,?_,hdeg,hc,hdiv⟩
  by_contra! hz
  have h0 := hP.remove (show P = F * X^a by rw [hf,mul_comm])
  have hu : act (X^a) u = 0 := act_unique hne h0.kills (by intro i hi; omega)
  apply not_fixed hx a
  refine (hr _ _ (by decide : 0 < 1)).mpr ⟨1,⟨one_ne_zero,fun _ => rfl⟩,?_⟩
  rw [mul_comm,act_mul,hu,map_zero]

def periodFactor (weighted : Bool) (m : ℕ) : ℕ := if weighted then m else 1

theorem period_orders (hx : 0 < x) (hr : ReadsPeriods x u weighted)
    (hP : LeastFilter u P) (h : FirstReturn x a p) :
    a = P.rootMultiplicity 0 ∧ a < P.natDegree ∧
    ∃ D, Orders D (P.natDegree-a) ∧ p ∣ periodFactor weighted (P.natDegree-a) * D.lcm id := by
  obtain ⟨ha,F,c,hf,hm,hdeg,hc,hdiv⟩ := transient_exact hx hr hP h
  have hne : F ≠ 0 := by intro he; simp [he] at hm
  refine ⟨ha,by omega,?_⟩
  rw [show P.natDegree-a = F.natDegree by omega]
  have recover {q : ℕ} {b : ℚ} (hq : 0 < q) (hb : ValidScale weighted b)
      (hd : F ∣ X^q-C b) : p ∣ q := by
    apply (h.least a q hq _).2
    apply (hr a q hq).mpr
    exact ⟨b,hb,hP.multiple (by rw [hf]; exact mul_dvd_mul_left _ hd)⟩
  cases weighted with
  | false =>
    rw [hc.2 rfl,map_one] at hdiv
    obtain ⟨D,hD,hd⟩ := cyclotomic_orders h.pos hne hdiv
    refine ⟨D,hD,?_⟩
    rw [show periodFactor false F.natDegree = 1 by rfl,one_mul]
    exact recover hD.pos (b := 1) ⟨one_ne_zero,fun _ => rfl⟩ (by rwa [map_one])
  | true =>
    obtain ⟨D,b,hD,hb,hd⟩ := scalar_orders hne h.pos hc.1 hdiv
    exact ⟨D,hD,recover (Nat.mul_pos hm hD.pos) ⟨hb,by simp⟩ hd⟩

/-- All data refer to the actual infinite trajectory. The boolean records
whether scale factors are allowed. The length L counts entries, not steps. -/
def Recovery (x : ℤ) (u : ℕ → ℚ) (weighted : Bool) (L : ℕ) : Prop :=
  ∃ (P : ℚ[X]) (a p : ℕ) (D : Finset ℕ),
    LeastFilter u P ∧ P.natDegree = centralRank u L ∧ FirstReturn x a p ∧
    a = P.rootMultiplicity 0 ∧ a < P.natDegree ∧ a+p ≤ 2^P.natDegree ∧
    Orders D (P.natDegree-a) ∧ p ∣ periodFactor weighted (P.natDegree-a) * D.lcm id

theorem recovery_of_filter (hx : 0 < x) (hr : ReadsPeriods x u weighted)
    (hl : 2 * centralRank u L ≤ L)
    (hP : LeastFilter u P) (hd : P.natDegree ≤ centralRank u L)
    (hp : 0 < p) (hs : a+p ≤ 2^centralRank u L) (hw : PeriodFrom x a p) :
    Recovery x u weighted L := by
  have hk := (hP.rank_eq (L := L) (by omega)).symm
  obtain ⟨a₀,p₀,h⟩ := FirstReturn.of_periodic ⟨a,p,hp,hw⟩
  obtain ⟨he,ht,D,hD,hdiv⟩ := period_orders hx hr hP h
  have hsmall := (h.before hp (hw 0)).trans hs
  rw [← hk] at hsmall
  exact ⟨P,a₀,p₀,D,hP,hk,h,he,ht,hsmall,hD,hdiv⟩

theorem quad_mono {r d : ℕ} (hr : r ≤ d) : quadLength r ≤ quadLength d :=
  Nat.div_le_div_right (Nat.mul_le_mul hr (Nat.add_le_add_right hr 3))

theorem state_recovery {N d : ℕ} (hx : 0 < x) (hr : stateRank x N ≤ d)
    (hN : quadLength d ≤ N) (hs : (x+1)*3^(d-1) < 2^(N-d+1)) :
    Recovery x (fun i => (orbit x i:ℚ)) false (N+1) := by
  have hq := (quad_mono hr).trans hN
  have hb : (x+1)*3^(stateRank x N-1) < 2^(N-stateRank x N+1) :=
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide) (Nat.sub_le_sub_right hr 1)) (by omega)) hs).trans_le
        (pow_le_pow_right₀ (by decide) (by omega))
  obtain ⟨P,hP,hk,a,p,hp,hs',he⟩ := state_certificate hx le_rfl hq hb
  exact recovery_of_filter hx (states_read x)
    ((quad_twice _).trans (hq.trans (Nat.le_succ _))) hP hk hp hs' he

theorem table_recovery {N d : ℕ} (o : Bool) (hx : 0 < x) (hr : tableRank x o N ≤ d)
    (hN : quadLength d ≤ N) (hs : (x+1)*5^d < 2^(N-d)) :
    Recovery x (fun i => (table x o i:ℚ)) true N := by
  have hq := (quad_mono hr).trans hN
  have hb : (x+1)*5^(tableRank x o N) < 2^(N-tableRank x o N) :=
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide) hr) (by omega)) hs).trans_le
        (pow_le_pow_right₀ (by decide) (by omega))
  obtain ⟨P,hP,hk,a,p,_,hp,hs',_,he⟩ := table_certificate o hx le_rfl hq hb
  exact recovery_of_filter hx (table_reads x o) ((quad_twice _).trans hq) hP hk hp hs' he

theorem Recovery.bound (h : Recovery x u weighted L) :
    ∃ a p, FirstReturn x a p ∧ a < centralRank u L ∧ a+p ≤ 2^centralRank u L ∧
      ∀ t, p ≤ periodFactor weighted (centralRank u L-a) * orderBound (centralRank u L-a) t := by
  obtain ⟨P,a,p,D,_,he,hp,_,ha,hs,hD,hd⟩ := h
  rw [← he]
  refine ⟨a,p,hp,ha,hs,fun t => ?_⟩
  have hm : 0 < P.natDegree-a := by omega
  have hf : 0 < periodFactor weighted (P.natDegree-a) := by
    unfold periodFactor
    split <;> omega
  exact (Nat.le_of_dvd (Nat.mul_pos hf hD.pos) hd).trans (Nat.mul_le_mul_left _ (hD.bound hm t))

end
end CollatzRank
