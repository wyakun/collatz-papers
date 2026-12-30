module

public import CollatzRank.CycleRank

/-! Computing the least period by polynomial divisibility. The test needs
only the finite kernel at its first deficient width and a known multiple. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {u : ℕ → ℚ} {x : ℤ} {P F : ℚ[X]} {a p L m : ℕ} {weighted : Bool}

theorem Orders.universal {D : Finset ℕ} (h : Orders D m) :
    D.lcm id ∣ Nat.lcmUpto (2*m) := by
  apply Finset.lcm_dvd
  intro i hi
  exact dvd_lcmUpto_totient (h.1 i hi)
    ((Finset.single_le_sum (f := Nat.totient) (fun _ _ => Nat.zero_le _) hi).trans h.2)

theorem LeastFilter.normalize (hp : LeastFilter u P) :
    ∃ Q, Q.Monic ∧ LeastFilter u Q ∧ Q.natDegree = P.natDegree := by
  have hq := monic_mul_leadingCoeff_inv hp.nonzero
  have h₁ : P ∣ P * C P.leadingCoeff⁻¹ := dvd_mul_right _ _
  have h₂ : P * C P.leadingCoeff⁻¹ ∣ P := by
    refine ⟨C P.leadingCoeff,?_⟩
    rw [mul_assoc,← map_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp.nonzero),map_one,mul_one]
  exact ⟨_,hq,⟨hq.ne_zero,hp.multiple h₁,fun _ he => h₂.trans (hp.divides _ he)⟩,
    (natDegree_le_of_dvd h₂ hp.nonzero).antisymm (natDegree_le_of_dvd h₁ hq.ne_zero)⟩

theorem LeastFilter.period_test (hp : LeastFilter u P) (hr : ReadsPeriods x u weighted)
    (hf : FirstReturn x a p) (he : P = X^a * F) {q : ℕ} (hq : 0 < q) :
    p ∣ q ↔ ∃ c, ValidScale weighted c ∧ F ∣ X^q-C c := by
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨c,hc,h⟩ := (hr a _ hq).mp (hf.period.multiple j)
    have hd := hp.divides _ h
    rw [he] at hd
    exact ⟨c,hc,(mul_dvd_mul_iff_left (by simp : (X:ℚ[X])^a ≠ 0)).mp hd⟩
  · rintro ⟨c,hc,hd⟩
    refine (hf.least a q hq ((hr a q hq).mpr ⟨c,hc,hp.multiple ?_⟩)).2
    rw [he]
    exact mul_dvd_mul_left _ hd

theorem Recovery.readout (h : Recovery x u weighted L) (hx : 0 < x)
    (hr : ReadsPeriods x u weighted) (hl : 2*centralRank u L ≤ L) :
    let k := centralRank u L
    ∃ P, P.Monic ∧ LeastFilter u P ∧ P.natDegree = k ∧
      (∀ Q : ℚ[X], Q.natDegree ≤ k →
        ((∀ i < L-k, act Q u i = 0) ↔ Q = P*C Q.leadingCoeff)) ∧
      ∃ a p F, FirstReturn x a p ∧ a = P.rootMultiplicity 0 ∧ P = X^a * F ∧
        0 < F.natDegree ∧ a+F.natDegree = k ∧
        p ∣ periodFactor weighted F.natDegree * Nat.lcmUpto (2*F.natDegree) ∧
        ∀ q : ℕ, 0 < q → (p ∣ q ↔ ∃ c, ValidScale weighted c ∧ F ∣ X^q-C c) := by
  obtain ⟨Q,a,p,_,hq,he,hp,_,_,_,ho,hd⟩ := h
  obtain ⟨P,hm,hP,hk⟩ := hq.normalize
  obtain ⟨ha,F,_,hf,hdF,hn,_,_⟩ := transient_exact hx hr hP hp
  refine ⟨P,hm,hP,hk.trans he,?_,a,p,F,hp,ha,hf,hdF,by omega,?_,
    fun _ hz => hP.period_test hr hp hf hz⟩
  · intro R hR
    rw [hP.permanent (by omega : centralRank u L + P.natDegree ≤ L)]
    exact ⟨fun hv => eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hm hv (by omega),
      fun hh => ⟨_,hh⟩⟩
  · rw [show F.natDegree = Q.natDegree-a by omega]
    exact hd.trans (mul_dvd_mul_left _ ho.universal)

end
end CollatzRank
