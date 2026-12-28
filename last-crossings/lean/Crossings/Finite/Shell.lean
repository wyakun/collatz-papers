module
public import Crossings.Finite.Block

/-! Subdivision in the clock with step size 1/h. Choose a cheapest cut
in each full strip of length L. Each strip pays for its own cut and the
intervening blocks have length at most 2L+2 in this clock. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry
variable {h : ℕ → ℝ} {a b i j N : ℕ} {L : ℝ}

/-- Elapsed normalized time. -/
def elapsed (h : ℕ → ℝ) (b : ℕ) : ℝ := ∑ i ∈ range b, (h i)⁻¹

structure Gradual (h : ℕ → ℝ) : Prop where
  one : ∀ i, 1 ≤ h i
  step : ∀ i, |h (i+1) - h i| ≤ 1

def levelAt (x : ℕ) : ℕ → ℝ := fun i => bits (step^[i] x)

theorem iter_pos {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < step^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [iterate_succ_apply']
    have pos (n : ℕ) (hn : 0 < n) : 0 < step n := by
      unfold step
      split <;> omega
    exact pos _ ih

theorem gradual_levelAt {x : ℕ} (hx : 0 < x) : Gradual (levelAt x) := by
  refine ⟨fun i => bits_one (iter_pos hx i),?_⟩
  intro i
  simpa [levelAt] using bits_dist x (i+1) i

namespace Gradual
variable (g : Gradual h)
include g

theorem pos (i : ℕ) : 0 < h i := lt_of_lt_of_le zero_lt_one (g.one i)

theorem tick (b : ℕ) : elapsed h (b+1) ≤ elapsed h b + 1 := by
  rw [elapsed,elapsed,sum_range_succ]
  exact add_le_add le_rfl (inv_le_one_of_one_le₀ (g.one b))

theorem mono : Monotone (elapsed h) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [elapsed,elapsed,sum_range_succ]
  exact le_add_of_nonneg_right (inv_nonneg.mpr (g.pos i).le)

theorem logstep (i : ℕ) :
    |Real.log (h (i+1)) - Real.log (h i)| ≤ 2 * (h i)⁻¹ := by
  have t (j k : ℕ) (e : h j - h k ≤ 1) :
      Real.log (h j) - Real.log (h k) ≤ (h k)⁻¹ := by
    rw [← Real.log_div (g.pos _).ne' (g.pos _).ne']
    apply (Real.log_le_sub_one_of_pos (div_pos (g.pos _) (g.pos _))).trans
    rw [← one_div,show h j / h k - 1 = (h j - h k) / h k by rw [sub_div,div_self (g.pos _).ne']]
    exact div_le_div_of_nonneg_right e (g.pos k).le
  obtain ⟨l,u⟩ := abs_le.mp (g.step i)
  rw [abs_le]
  constructor
  · have e := t i (i+1) (by linarith)
    have b : (h (i+1))⁻¹ ≤ 2 * (h i)⁻¹ := by
      rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (g.pos _) (g.pos _)]
      linarith [g.one (i+1)]
    linarith
  · linarith [t (i+1) i u,inv_pos.mpr (g.pos i)]

theorem logdiff (l : a ≤ b) :
    |Real.log (h b) - Real.log (h a)| ≤ 2 * (elapsed h b - elapsed h a) := by
  induction b, l using Nat.le_induction with
  | base => simp
  | succ b l ih =>
    have e := g.logstep b
    rw [show elapsed h (b+1) = elapsed h b + (h b)⁻¹ by rw [elapsed,elapsed,sum_range_succ]]
    rw [abs_le] at e ih ⊢
    constructor <;> linarith

theorem comparable (l : a ≤ b) (e : elapsed h b - elapsed h a ≤ L) :
    h b ≤ Real.exp (2*L) * h a ∧ h a ≤ Real.exp (2*L) * h b := by
  obtain ⟨s,t⟩ := abs_le.mp (g.logdiff l)
  exact ⟨(Real.log_le_log_iff (g.pos b) (mul_pos (Real.exp_pos _) (g.pos a))).mp (by
      rw [Real.log_mul (Real.exp_pos _).ne' (g.pos _).ne',Real.log_exp]
      linarith),
    (Real.log_le_log_iff (g.pos a) (mul_pos (Real.exp_pos _) (g.pos b))).mp (by
      rw [Real.log_mul (Real.exp_pos _).ne' (g.pos _).ne',Real.log_exp]
      linarith)⟩

theorem length (l : a ≤ b) (e : elapsed h b - elapsed h a ≤ L) :
    ((b-a : ℕ) : ℝ) ≤ L * Real.exp (2*L) * h a := by
  let m := Real.exp (2*L) * h a
  have p : 0 < m := mul_pos (Real.exp_pos _) (g.pos a)
  have s : ∑ _i ∈ Finset.Ico a b, (1:ℝ) ≤ ∑ i ∈ Finset.Ico a b, m * (h i)⁻¹ := by
    apply sum_le_sum
    intro i hi
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    rw [← div_eq_mul_inv,one_le_div (g.pos i)]
    exact (g.comparable lo (by linarith [g.mono up.le])).1
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,← mul_sum,sum_Ico_eq_sub _ l] at s
  rw [mul_assoc,mul_comm L]
  exact s.trans (mul_le_mul_of_nonneg_left e p.le)

theorem cut (lp : 0 < L) (enough : L ≤ elapsed h N - elapsed h b) :
    ∃ j c, b < j ∧ j ≤ N ∧ b ≤ c ∧ c < j ∧
      elapsed h j - elapsed h b ≤ L+1 ∧ h c ≤ ((j:ℝ)-b)/L := by
  have ex : ∃ j, L ≤ elapsed h j - elapsed h b := ⟨N,enough⟩
  let j := Nat.find ex
  have bound : j ≤ N := Nat.find_min' ex enough
  have d : L ≤ elapsed h j - elapsed h b := Nat.find_spec ex
  have lb : b < j := by
    by_contra! e
    linarith [g.mono e]
  have u : elapsed h j - elapsed h b ≤ L+1 := by
    have lt : elapsed h (j-1) - elapsed h b < L :=
      lt_of_not_ge (Nat.find_min ex (show j-1 < j by omega))
    have t := g.tick (j-1)
    rw [show j-1+1 = j by omega] at t
    linarith
  obtain ⟨c,hc,min⟩ := Finset.exists_min_image (Finset.Ico b j) h
    ⟨b,mem_Ico.mpr ⟨le_rfl,lb⟩⟩
  obtain ⟨s,t⟩ := mem_Ico.mp hc
  refine ⟨j,c,lb,bound,s,t,u,(le_div_iff₀ lp).mpr ?_⟩
  have e : ∑ i ∈ Finset.Ico b j, h c * (h i)⁻¹ ≤ ∑ _i ∈ Finset.Ico b j, (1:ℝ) := by
    apply sum_le_sum
    intro i hi
    rw [← div_eq_mul_inv,div_le_one (g.pos i)]
    exact min i hi
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.cast_sub lb.le,← mul_sum,
    sum_Ico_eq_sub _ lb.le] at e
  exact (mul_le_mul_of_nonneg_left d (g.pos c).le).trans e

/-- A local estimate on every block at normalized distance ≤ 2L+2
can be summed with a total cost of at most A N/L for the internal cuts.
The discount m in the first block is retained. -/
theorem chain {A m : ℝ} {F : ℕ → ℝ}
    (l : a ≤ N) (lp : 0 < L) (ap : 0 ≤ A) (mp : 0 ≤ m)
    (block : ∀ i j, a ≤ i → i ≤ j → j ≤ N → elapsed h j - elapsed h i ≤ 2*L+2 →
      F j - F i ≤ A * h i - m) :
    F N - F a ≤ A * h a - m + A * (N/L) := by
  suffices ∀ n b i : ℕ, N-b=n → a ≤ i → i ≤ b → b ≤ N →
      elapsed h b - elapsed h i ≤ L+1 →
      F N - F i ≤ A * h i - m + A * (((N:ℝ)-b)/L) by
    have e := this _ a a rfl le_rfl le_rfl l (by linarith)
    exact e.trans (by gcongr; exact sub_le_self _ (Nat.cast_nonneg _))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b i eq ia ib bn time
    by_cases done : elapsed h N - elapsed h b ≤ L
    · exact (block i N ia (ib.trans bn) le_rfl (by linarith)).trans
        (le_add_of_nonneg_right (mul_nonneg ap (div_nonneg
          (sub_nonneg.mpr (by exact_mod_cast bn)) lp.le)))
    obtain ⟨j,c,bj,jn,bc,cj,len,cost⟩ := g.cut lp (le_of_not_ge done)
    have loc := block i c ia (ib.trans bc) (cj.le.trans jn) (by linarith [g.mono cj.le])
    have recu := ih (N-j) (by omega) j c rfl (ia.trans (ib.trans bc)) cj.le jn
      (by linarith [g.mono bc])
    rw [show A * (((N:ℝ)-b)/L) = A * (((N:ℝ)-j)/L) + A * (((j:ℝ)-b)/L) by ring]
    linarith only [loc,recu,mp,mul_le_mul_of_nonneg_left cost ap]

end Gradual

end Finite
end Crossings
