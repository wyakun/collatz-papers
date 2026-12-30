module

public import CollatzRank.PeriodTest
public import CollatzRank.StateCost
public import CollatzRank.ShortRelation
public import CollatzRank.SourceFilter

/-! Interfaces matching the finite tests in the article. In particular the
kernel, the period test and all bounds refer to the *same* return. -/

@[expose] public section
namespace CollatzRank

open Polynomial Real
noncomputable section

variable {x : ℤ} {u : ℕ → ℚ} {a p L : ℕ} {weighted : Bool}

theorem FirstReturn.unique {s q : ℕ} (hf : FirstReturn x a p) (hg : FirstReturn x s q) :
    a = s ∧ p = q := by
  obtain ⟨ha,hp⟩ := hf.least s q hg.pos hg.period
  obtain ⟨hs,hq⟩ := hg.least a p hf.pos hf.period
  exact ⟨ha.antisymm hs,Nat.dvd_antisymm hp hq⟩

/-- The conclusions of Theorems 1.1 and 1.2. The rank and the range of
all tests are computed from the supplied data. -/
def ReturnData (x : ℤ) (u : ℕ → ℚ) (weighted : Bool) (L : ℕ) : Prop :=
  let k := centralRank u L
  ∃ (P F : ℚ[X]) (a p : ℕ) (D : Finset ℕ),
    P.Monic ∧ LeastFilter u P ∧ P.natDegree = k ∧
    (∀ Q : ℚ[X], Q.natDegree ≤ k →
      ((∀ i < L-k, act Q u i = 0) ↔ Q = P*C Q.leadingCoeff)) ∧
    (∀ J, 2*k ≤ J → centralRank u J = k) ∧
    (∀ w, w+k ≤ L → ∀ Q : ℚ[X], Q.natDegree ≤ w →
      ((∀ i < L-w, act Q u i = 0) ↔ P ∣ Q)) ∧
    FirstReturn x a p ∧ a = P.rootMultiplicity 0 ∧ P = X^a * F ∧ F.coeff 0 ≠ 0 ∧
    a < k ∧ a+p ≤ 2^k ∧ a+F.natDegree = k ∧
    (∀ q : ℕ, 0 < q → (p ∣ q ↔ ∃ c, ValidScale weighted c ∧ F ∣ X^q-C c)) ∧
    let m := k-a
    let η := periodFactor weighted m
    Orders D m ∧ p ∣ η * D.lcm id ∧ p ∣ η * Nat.lcmUpto (2*m) ∧
    (∀ t, p ≤ η * orderBound m t) ∧ log p ≤ 11*√((m:ℝ)*log (2*m))

theorem Recovery.data (h : Recovery x u weighted L) (hx : 0 < x)
    (hr : ReadsPeriods x u weighted) (hl : 2*centralRank u L ≤ L) :
    ReturnData x u weighted L := by
  obtain ⟨P,hmon,hP,hk,hker,a,p,F,hf,ha,he,hm,hdeg,hd,htest⟩ :=
    h.readout hx hr hl
  obtain ⟨_,_,D,hD,hpd⟩ := period_orders hx hr hP hf
  rw [hk] at hD hpd
  obtain ⟨s,q,hg,hsmall,hs,hb⟩ := h.bound
  obtain ⟨rfl,rfl⟩ := hf.unique hg
  obtain ⟨s,q,hg,_,_,hlog⟩ := h.log_period
  obtain ⟨rfl,rfl⟩ := hf.unique hg
  have hn : F.coeff 0 ≠ 0 := by
    intro hz
    obtain ⟨c,hc,hdiv⟩ := (htest p hf.pos).mp dvd_rfl
    have hzero := X_dvd_iff.mp ((X_dvd_iff.mpr hz).trans hdiv)
    rw [coeff_sub,coeff_X_pow,coeff_C_zero,ite_eq_right hf.pos.ne,zero_sub] at hzero
    exact neg_ne_zero.mpr hc.1 hzero
  rw [show F.natDegree = centralRank u L-a by omega] at hd
  refine ⟨P,F,a,p,D,hmon,hP,hk,hker,?_,?_,hf,ha,he,hn,hsmall,hs,hdeg,htest,
    hD,hpd,hd,hb,hlog⟩
  · intro J hJ
    exact (hP.rank_eq (by omega)).trans hk
  · intro w hw Q _
    exact hP.permanent (by omega) Q

theorem state_return_data {N d : ℕ} (hx : 0 < x) (hr : stateRank x N ≤ d)
    (hN : quadLength d ≤ N) (hs : (x+1)*3^(d-1) < 2^(N-d+1)) :
    ReturnData x (fun i => (orbit x i:ℚ)) false (N+1) :=
  (state_recovery hx hr hN hs).data hx (states_read x)
    ((quad_twice _).trans ((quad_mono hr).trans (hN.trans (Nat.le_succ _))))

theorem table_return_data {N d : ℕ} (o : Bool) (hx : 0 < x) (hr : tableRank x o N ≤ d)
    (hN : quadLength d ≤ N) (hs : (x+1)*5^d < 2^(N-d)) :
    ReturnData x (fun i => (table x o i:ℚ)) true N :=
  (table_recovery o hx hr hN hs).data hx (table_reads x o)
    ((quad_twice _).trans ((quad_mono hr).trans hN))

/-- Lemma 2.3, including the stated one-norm bound. -/
theorem small_relation {ι : Type*} [Finite ι] {r V : ℕ}
    (A : Matrix ι (Fin (2*r+1)) ℚ) (hr : A.rank ≤ r) (hV : 0 < V)
    (hu : ∀ i, ∃ s : ℚ, ∃ u : Fin (2*r+1) → ℕ, (∀ j, u j ≤ V) ∧
       ∀ j, A i j = s * u j) :
    ∃ c : Fin (2*r+1) → ℤ, (0 < ∑ j, |c j|) ∧ (∑ j, |c j|) ≤ (2*(r:ℤ)+1)^2*V ∧
      ∀ i, ∑ j, (c j:ℚ) * A i j = 0 := by
  obtain ⟨c,hc,hw,h⟩ := matrix_short_relation A hr hu (double_box r V hV)
  exact ⟨c,hc,hw.trans_eq (by push_cast; ring),h⟩

/-- Lemma 2.4 for two sequences having a common minimal polynomial. -/
theorem common_ratio {v : ℕ → ℚ} {F : ℚ[X]} (hu : LeastFilter u F)
    (hv : LeastFilter v F) (hm : 0 < F.natDegree) (h₀ : F.coeff 0 ≠ 0) (j : ℕ) :
    let Δ (z : ℕ → ℚ) (t : ℕ) := (squareAt z F.natDegree t).det
    Δ u j ≠ 0 ∧ Δ v 0 ≠ 0 ∧ Δ v j ≠ 0 ∧ Δ u 0 ≠ 0 ∧
      Δ u j * Δ v 0 = Δ v j * Δ u 0 :=
  ⟨hu.det_ne hm h₀ j,hv.det_ne hm h₀ 0,hv.det_ne hm h₀ j,hu.det_ne hm h₀ 0,
    hankel_transport hu.isSolution hv.isSolution j⟩

open Submodule in
/-- Lemma 5.1, using all translates to define the space V. -/
theorem propagation {P : ℚ[X]} (hp : P ≠ 0) (hu : act P u = 0)
    (c w : ℕ → ℚ) (s : ℚ) :
    let V := span ℚ (Set.range (tailAt u))
    forward ℚ c - s • c ∈ V →
    w ∈ span ℚ {z | (∃ a ∈ V, ∃ b ∈ V, z = a*b) ∨ (∃ a ∈ V, z = c*a)} →
    (∀ i < quadLength P.natDegree, w i = 0) → w = 0 := by
  intro V hc hw hz
  obtain ⟨hu',hV⟩ := shift_span hp hu
  have hle : V ≤ span ℚ (Set.range (firstTails u P.natDegree)) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hV.tail hu' j
  apply quad_initial hV (hle hc) _ hz
  refine span_le.mpr ?_ hw
  rintro _ (⟨a,ha,b,hb,rfl⟩|⟨a,ha,rfl⟩)
  · exact quad_prod c (hle ha) (hle hb)
  · exact quad_c c (hle ha)

/-- Lemma 8.1 in the form of a least positive period. -/
theorem difference_least_period {j : ℕ} (hx : 0 < x) (hf : FirstReturn x a p)
    (hj : 0 < j) (hjp : j < p) :
    let Δ (t : ℕ) := orbit x (a+t+j)-orbit x (a+t)
    IsLeast {k : ℕ | 0 < k ∧ ∀ t, Δ (t+k) = Δ t} p := by
  intro Δ
  refine ⟨⟨hf.pos,fun t => ?_⟩,?_⟩
  · unfold Δ
    rw [show a+(t+p)+j = a+p+(t+j) by omega,hf.period,
      show a+(t+p) = a+p+t by omega,hf.period,Nat.add_assoc a t j]
  · rintro k ⟨hk,h⟩
    by_contra! hkp
    apply first_difference_period hx hf hj hjp hk hkp
    intro t
    have he := h t
    unfold Δ at he
    rw [show a+(t+k)+j = a+t+j+k by omega,← Nat.add_assoc] at he
    omega

end
end CollatzRank
