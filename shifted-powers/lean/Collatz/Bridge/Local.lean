module

public import Collatz.Bridge.Stirling
public import Collatz.Bridge.Lattice

/-!
# A uniform local estimate on both moving lattices
-/

@[expose] public section

namespace Collatz.Bridge

open Finset Classical Filter Rates
open scoped Topology

variable {q A ε : ℝ}

theorem uniform_atom (hq : Bias q) (A : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k l : ℕ, k+l=n → |(k:ℝ)-n*q| ≤ A →
      |rt n * Rates.atom q n k - density q| < ε := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose n hn k l hkl ha hb using h
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hf := atom_limit hq ht (Eventually.of_forall hkl) (Eventually.of_forall ha)
  obtain ⟨i,hi⟩ := ((Metric.tendsto_nhds.mp hf) ε he).exists
  rw [Real.dist_eq] at hi
  exact not_lt.mpr (hb i) hi

namespace Line

variable {D : Line} {m n : ℕ} {x : ℝ}

lemma atom_eq (D : Line) (p : ℝ) (n k : ℕ) :
    D.atom p n (D.e*((k:ℝ)-n*D.q)) = Rates.atom p n k := by
  rw [Line.atom,law_prob,Rates.atom]
  apply prob_congr
  intro w
  rw [rise_ofFn,height,mul_right_inj' D.sign,sub_left_inj,Nat.cast_inj]
  rfl

lemma compatible_nat (hD : D.Regular) (h : D.Compatible n x)
    (hx : |x| ≤ A) (h₁ : A ≤ n*D.q) (h₂ : A ≤ n*(1-D.q)) :
    ∃ k : ℕ, k ≤ n ∧ x = D.e * ((k:ℝ)-n*D.q) ∧ |(k:ℝ)-n*D.q| ≤ A := by
  obtain ⟨i,rfl⟩ := h
  rw [hD.abs] at hx
  have hi : 0 ≤ i := by exact_mod_cast (show (0:ℝ) ≤ i by linarith [(abs_le.mp hx).1])
  have hn : i ≤ (n:ℤ) := by exact_mod_cast (show (i:ℝ) ≤ n by linarith [(abs_le.mp hx).2])
  refine ⟨i.toNat,by omega,?_⟩
  rw [← Int.cast_natCast i.toNat, Int.toNat_of_nonneg hi]
  exact ⟨rfl,hx⟩

lemma center_eventually (hD : D.Regular) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A ≤ n*D.q ∧ A ≤ n*(1-D.q) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact ((ht.atTop_mul_const hD.1.1).eventually (eventually_ge_atTop A)).and
    ((ht.atTop_mul_const hD.1.compl.1).eventually (eventually_ge_atTop A))

theorem local_limit (hD : D.Regular) (A : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, D.Compatible n x → |x| ≤ A →
      |rt n * D.atom D.q n x - density D.q| < ε := by
  filter_upwards [uniform_atom hD.1 A he,center_eventually hD A] with n hn hc x hx hA
  obtain ⟨k,hk,rfl,he⟩ := compatible_nat hD hx hA hc.1 hc.2
  rw [atom_eq]
  exact hn k (n-k) (by omega) he

lemma atom_upper (hD : D.Regular) (n : ℕ) (x : ℝ) :
    D.atom D.q n x * rt n ≤ 1 / varBit D.q := by
  by_cases h : ∃ w ∈ bag n, D.rise w = x
  · obtain ⟨w,hw,rfl⟩ := h
    unfold rise
    rw [mem_bag.mp hw,atom_eq]
    exact Rates.atom_upper hD.1 _ _
  have he : D.atom D.q n x = 0 := by
    rw [Line.atom,law]
    apply sum_eq_zero
    intro w hw
    simp only [mem_filter] at hw
    exact (h ⟨w,hw⟩).elim
  rw [he,zero_mul]
  exact div_nonneg zero_le_one (varBit_pos hD.1).le

lemma atom_nonneg (hD : D.Regular) (n : ℕ) (x : ℝ) : 0 ≤ D.atom D.q n x :=
  law_nonneg hD.1 _ _

end Line

end Collatz.Bridge
