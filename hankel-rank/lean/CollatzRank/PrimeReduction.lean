module

public import CollatzRank.Article

/-! Recover the least return from a monic finite kernel vector. The
argument uses polynomial remainders and a terminating prime reduction.
It works with any positive initial multiple and either scale convention. -/

@[expose] public section
namespace CollatzRank
open Polynomial

variable {p B q : ℕ} {weighted : Bool} {F : ℚ[X]}

/-- If a multiple is too large, a prime can be removed. -/
theorem removable_prime (hB : 0 < B) (hd : p ∣ B) (hne : B ≠ p) :
    ∃ ℓ ∈ B.primeFactors, p ∣ B / ℓ := by
  obtain ⟨n,rfl⟩ := hd
  obtain ⟨ℓ,hℓ,j,rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 from by
    intro h
    exact hne (by rw [h,mul_one]))
  refine ⟨ℓ,Nat.mem_primeFactors.mpr ⟨hℓ,?_,hB.ne'⟩,?_⟩
  · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [mul_left_comm, Nat.mul_div_cancel_left _ hℓ.pos]
    exact dvd_mul_right _ _

/-- At each step use the smallest prime passing the test. -/
def stripPrimes (test : ℕ → Bool) (B : ℕ) : ℕ :=
  let S := B.primeFactors.filter (fun ℓ => test (B/ℓ) = true)
  if h : S.Nonempty then stripPrimes test (B / S.min' h) else B
termination_by B
decreasing_by
  have hi := Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.min'_mem S h)).1
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hi.2.2) hi.1.one_lt

theorem stripPrimes_eq {test : ℕ → Bool}
    (ht : ∀ q, 0 < q → (p ∣ q ↔ test q = true)) (hB : 0 < B) (hd : p ∣ B) :
    stripPrimes test B = p := by
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    rw [stripPrimes]
    split
    · rename_i h
      obtain ⟨hm,hpass⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h)
      obtain ⟨hl,hdiv,_⟩ := Nat.mem_primeFactors.mp hm
      have hq := Nat.div_pos (Nat.le_of_dvd hB hdiv) hl.pos
      exact ih _ (Nat.div_lt_self hB hl.one_lt) hq ((ht _ hq).mpr hpass)
    · rename_i h
      by_contra hne
      obtain ⟨ℓ,hl,hd'⟩ := removable_prime hB hd hne
      obtain ⟨hp,hdiv,_⟩ := Nat.mem_primeFactors.mp hl
      have hq := Nat.div_pos (Nat.le_of_dvd hB hdiv) hp.pos
      exact h ⟨ℓ,Finset.mem_filter.mpr ⟨hl,(ht _ hq).mp hd'⟩⟩

noncomputable section

/-- Test whether the remainder is an admissible constant. -/
def periodCheck (weighted : Bool) (F : ℚ[X]) (q : ℕ) : Bool :=
  let R := X^q % F
  decide (R = C (R.coeff 0) ∧ R.coeff 0 ≠ 0 ∧ (weighted = false → R.coeff 0 = 1))

theorem periodCheck_iff (hm : 0 < F.natDegree) :
    periodCheck weighted F q = true ↔ ∃ c, ValidScale weighted c ∧ F ∣ X^q-C c := by
  simp only [periodCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨he,hc⟩
    refine ⟨_,hc,?_⟩
    rw [← he, EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  · rintro ⟨c,hc,hd⟩
    have hn : F ≠ 0 := by rintro rfl; simp at hm
    have hdeg : 0 < F.degree := by
      rw [degree_eq_natDegree hn]
      exact_mod_cast hm
    rw [mod_eq_of_dvd_sub hd, (Polynomial.mod_eq_self_iff hn).mpr
      (degree_C_le.trans_lt hdeg), coeff_C_zero]
    exact ⟨rfl,hc⟩

/-- The only data required after the kernel computation. -/
def readReturn (weighted : Bool) (P : ℚ[X]) : ℕ × ℕ :=
  let a := P.rootMultiplicity 0
  let F := P / X^a
  let m := F.natDegree
  (a,stripPrimes (periodCheck weighted F) (periodFactor weighted m * Nat.lcmUpto (2*m)))

/-- The monic kernel vector at the central rank determines both times.
The kernel equation only uses the supplied word. -/
theorem ReturnData.readReturn_correct {x : ℤ} {u : ℕ → ℚ} {L : ℕ} (h : ReturnData x u weighted L)
    {Q : ℚ[X]} (hQ : Q.Monic) (hd : Q.natDegree ≤ centralRank u L)
    (hk : ∀ i < L-centralRank u L, act Q u i = 0) :
    FirstReturn x (readReturn weighted Q).1 (readReturn weighted Q).2 := by
  obtain ⟨P,F,a,p,D,_,_,_,hker,_,_,hf,ha,he,_,hlt,_,hdeg,htest,_,_,hm,_⟩ := h
  have heq := (hker Q hd).mp hk
  rw [hQ.leadingCoeff,map_one,mul_one] at heq
  subst Q
  have hF : P / X^a = F :=
    (EuclideanDomain.eq_div_of_mul_eq_right (by simp : (X:ℚ[X])^a ≠ 0) he.symm).symm
  have hdF : 0 < F.natDegree := by omega
  have hη : 0 < periodFactor weighted F.natDegree := by
    cases weighted <;> simp [periodFactor,hdF]
  rw [show centralRank u L - a = F.natDegree by omega] at hm
  have ht : ∀ q, 0 < q → (p ∣ q ↔ periodCheck weighted F q = true) :=
    fun q hq => (htest q hq).trans (periodCheck_iff hdF).symm
  simp only [readReturn, ← ha, hF, stripPrimes_eq ht (Nat.mul_pos hη (Nat.lcmUpto_pos _)) hm]
  exact hf

end
end CollatzRank
